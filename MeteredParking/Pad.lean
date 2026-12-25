module

public import MeteredParking.Mass

@[expose] public section

namespace Pad
open Finset
open scoped Classical

variable {m n h j : ℕ}

/-- All completions of the part of block j inside the word belong to B. -/
noncomputable def lift (m h j : ℕ) (B : Finset (Fin h → Fin n)) (hh : 0 < h) :
    Finset (Fin m → Fin n) :=
  univ.filter fun a => ∀ w : Fin h → Fin n,
    (∀ i : Fin m, i.val / h = j → w ⟨i.val % h, Nat.mod_lt _ hh⟩ = a i) → w ∈ B

private def block (j : ℕ) (a : Fin m → Fin n) (v : Fin h → Fin n) (r : Fin h) : Fin n :=
  if hr : r.val + j*h < m then a ⟨r.val + j*h,hr⟩ else v r

private def rest (j : ℕ) (hh : 0 < h) (a : Fin m → Fin n) (v : Fin h → Fin n)
    (i : Fin m) : Fin n :=
  if i.val / h = j then v ⟨i.val % h, Nat.mod_lt _ hh⟩ else a i

private lemma agree (hh : 0 < h) (a : Fin m → Fin n) (v : Fin h → Fin n)
    (i : Fin m) (hi : i.val / h = j) :
    block j a v ⟨i.val % h, Nat.mod_lt _ hh⟩ = a i := by
  have he : i.val % h + j*h = i.val := by
    rw [← hi,Nat.mul_comm _ h,Nat.mod_add_div]
  have hl : i.val % h + j*h < m := he.symm ▸ i.isLt
  simp only [block,dite_eq_left hl]
  exact congrArg a (Fin.ext he)

/-- Exchange the visible part of block j with the same positions in a free word
of length h. The free suffix supplies the missing letters of the last block. -/
theorem bound {m h j n : ℕ} (_hn : 0 < n) (hh : 0 < h) (B : Finset (Fin h → Fin n)) :
    (lift m h j B hh).card * n^h ≤ B.card * n^m := by
  let f : (lift m h j B hh) × (Fin h → Fin n) → B × (Fin m → Fin n) := fun p =>
    (⟨block j p.1.val p.2, (mem_filter.mp p.1.property).2 _ (agree hh _ _)⟩,
     rest j hh p.1.val p.2)
  have hf : Function.Injective f := by
    rintro ⟨a,v⟩ ⟨a',v'⟩ eq
    have hb : block j a.val v = block j a'.val v' := congrArg (fun p => p.1.val) eq
    have hr : rest j hh a.val v = rest j hh a'.val v' := congrArg Prod.snd eq
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext i
      by_cases hi : i.val / h = j
      · rw [← agree hh a.val v i hi,hb,agree hh _ _ i hi]
      · simpa only [rest,ite_eq_right hi] using congrFun hr i
    · funext r
      by_cases hlt : r.val + j*h < m
      · have recov := congrFun hr ⟨r.val + j*h,hlt⟩
        simpa only [rest,Nat.add_mul_div_right _ _ hh,Nat.div_eq_of_lt r.isLt,
          Nat.zero_add,ite_true,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt r.isLt] using recov
      · simpa only [block,dite_eq_right hlt] using congrFun hb r
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_finsetCard] using
    Nat.card_le_card_of_injective f hf

end Pad
