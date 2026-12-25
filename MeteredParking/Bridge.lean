module

public import MeteredParking.Shield
public import MeteredParking.BlockCount
public import MeteredParking.BlockLower
public import MeteredParking.Flux

@[expose] public section

open Finset WordModel

namespace Metered
variable {m n t K h : ℕ}

def Admissible (w : Fin h → Fin n) (K : ℕ) : Prop :=
  ∀ l x : ℕ, l < x → x ≤ n →
    Flux.scale K * (K+2) * (Flux.demand w univ l x).card ≤
      Flux.scale K * (x-l) + (n-x)

theorem good_product (hh : 0 < h) (E : Finset (Fin h → Fin n))
    (ok : ∀ w ∈ E, Admissible w K) :
    E.card ^ ((m+h-1)/h) ≤ Nat.card {a : Fin m → Fin n // Flux.Good a (fun i => i.val / h) K}
      * n ^ (((m+h-1)/h)*h - m) := by
  apply BlockLower.product_bound hh E (fun a => Flux.Good a (fun i => i.val / h) K)
  intro a ha b l x hl hx
  let S := Flux.demand a (Flux.bucket (fun i => i.val / h) b) l x
  by_cases hS : S.Nonempty
  · obtain ⟨i,hi⟩ := hS
    have hv (r) (hr : r ∈ S) : r.val / h = b := (mem_filter.mp (mem_filter.mp hr).1).2
    have he := hv i hi
    have hp := Nat.div_mul_le_self i.val h
    have hb : b < (m+h-1)/h := by
      rw [Nat.lt_div_iff_mul_lt hh]
      rw [he] at hp
      omega
    obtain ⟨w,hw,ha'⟩ := ha b hb
    let g (r : Fin m) : Fin h := ⟨r.val % h, Nat.mod_lt _ hh⟩
    have hle : S.card ≤ (Flux.demand w univ l x).card := by
      apply card_le_card_of_injOn g
      · intro j hj
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        dsimp only [g]
        rw [ha' j (hv j hj)]
        exact (mem_filter.mp hj).2
      · intro j hj k hk hEq
        have hmod : j.val % h = k.val % h := congrArg Fin.val hEq
        have h1 := Nat.mod_add_div j.val h
        have h2 := Nat.mod_add_div k.val h
        rw [hv j hj,hmod] at h1
        rw [hv k hk] at h2
        exact Fin.ext (by omega)
    exact (Nat.mul_le_mul_left _ hle).trans (ok w hw l x hl hx)
  · change _ * S.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hS]

theorem block_lower (hh : 0 < h) (ht : t+h ≤ K*h) (E : Finset (Fin h → Fin n))
    (ok : ∀ w ∈ E, Admissible w K) :
    E.card ^ ((m+h-1)/h) ≤ Shield.total m n t * n ^ (((m+h-1)/h)*h - m) := by
  refine (good_product hh E ok).trans (Nat.mul_le_mul_right _ (Shield.include_count ?_))
  intro a ha y hr hf
  exact Flux.safe ha (Flux.span_blocks hh ht) hr hf

theorem upper (m n s : ℕ) : count m n s ≤
    ((n-s)*(n+1)^s)^(m/(s+1)) * n^(m%(s+1)) :=
  BlockCount.block_bound m n s

end Metered
