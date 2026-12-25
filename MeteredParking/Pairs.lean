module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Choose

@[expose] public section

namespace Pairs
open Finset

/-- Two preferences in the last W sites whose separation is in (t,s]. -/
def bad (m n t s W : ℕ) : Finset (Fin m → Fin n) :=
  univ.filter fun a => ∃ i j : Fin m, i.val+t < j.val ∧ j.val ≤ i.val+s ∧
    n ≤ (a i).val + W ∧ n ≤ (a j).val + W

/-- Encode one witnessing pair, then overwrite its two distinct coordinates
with arbitrary letters. The stored distances from the right recover the word. -/
theorem bound (m n t s W : ℕ) :
    (bad m n t s W).card * n^2 ≤ n^m * m * (s-t) * W^2 := by
  let S := bad m n t s W
  have pair (a : S) : ∃ i j : Fin m, i.val+t < j.val ∧ j.val ≤ i.val+s ∧
      n ≤ (a.val i).val + W ∧ n ≤ (a.val j).val + W :=
    (mem_filter.mp a.property).2
  choose i j h using pair
  let encode : S × Fin n × Fin n → (Fin m → Fin n) × Fin m × Fin (s-t) × Fin W × Fin W :=
    fun ⟨a,x,y⟩ => by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h a
      exact (fun k => if k = i a then x else if k = j a then y else a.val k,
        i a, ⟨(j a).val - (i a).val - t - 1, by omega⟩,
        ⟨n - (a.val (i a)).val - 1, by omega⟩, ⟨n - (a.val (j a)).val - 1, by omega⟩)
  have hinj : Function.Injective encode := by
    rintro ⟨a,x,y⟩ ⟨b,v,w⟩ he
    obtain ⟨ha,_,_,_⟩ := h a
    obtain ⟨hb,_,_,_⟩ := h b
    simp only [encode, Prod.mk.injEq] at he
    obtain ⟨hf,hi,hr,hx,hy⟩ := he
    have hj : j a = j b := by
      replace hr := congrArg Fin.val hr
      dsimp at hr
      rw [hi] at ha hr
      exact Fin.ext (by omega)
    have hne : j b ≠ i b := by
      intro e
      rw [e] at hb
      omega
    rw [hi,hj] at hf
    have ex : x = v := by simpa using congrFun hf (i b)
    have ey : y = w := by simpa [hne] using congrFun hf (j b)
    have hab : a = b := by
      apply Subtype.ext
      funext k
      by_cases hk : k = i b
      · replace hx := congrArg Fin.val hx
        dsimp at hx
        rw [hi] at hx
        rw [hk]
        exact Fin.ext (by omega)
      by_cases hl : k = j b
      · replace hy := congrArg Fin.val hy
        dsimp at hy
        rw [hj] at hy
        rw [hl]
        exact Fin.ext (by omega)
      simpa [hk,hl] using congrFun hf k
    rw [hab,ex,ey]
  have hc := Nat.card_le_card_of_injective encode hinj
  simpa only [S,Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_finsetCard,
    sq,mul_assoc] using hc

end Pairs
