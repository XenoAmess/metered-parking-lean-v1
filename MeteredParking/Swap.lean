module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Choose

@[expose] public section

namespace Swap
open Finset

def high {m n : ℕ} (a : Fin m → Fin n) (L : ℕ) : Finset (Fin m) :=
  univ.filter fun i => n ≤ (a i).val + L

private noncomputable def tag {m P : ℕ} {S : Finset (Fin m)}
    (bound : S.card ≤ P) {i : Fin m} (hi : i ∈ S) : Fin P :=
  (S.equivFin ⟨i,hi⟩).castLE bound

private lemma recover {m P : ℕ} {S T : Finset (Fin m)}
    {hs : S.card ≤ P} {ht : T.card ≤ P} {i j : Fin m} {hi : i ∈ S} {hj : j ∈ T}
    (e : S = T) (eq : tag hs hi = tag ht hj) : i = j := by
  subst T
  have h : S.equivFin ⟨i,hi⟩ = S.equivFin ⟨j,hj⟩ := Fin.ext (congrArg (fun x : Fin P => x.val) eq)
  exact congrArg Subtype.val (S.equivFin.injective h)

/-- The two ranks and the time difference recover the two positions of the
transposition. The original word then fixes the injective list of partners. -/
theorem bound {m n t s L P h : ℕ} {A E : Finset (Fin m → Fin n)}
    (wit : ∀ a ∈ A, ∃ i j : Fin m, i.val+t < j.val ∧ j.val ≤ i.val+s ∧
      ∃ f : Fin h → Fin m, Function.Injective f ∧
        ∀ u, let b := a ∘ Equiv.swap i (f u)
             b ∈ E ∧ (high b L).card ≤ P ∧ f u ∈ high b L ∧ j ∈ high b L) :
    A.card*h ≤ E.card * P^2 * (s-t) := by
  classical
  choose i j lt le f inj ok using fun a : A => wit a.val a.property
  let code : A × Fin h → E × (Fin P × Fin P) × Fin (s-t) := fun x =>
    (⟨_,(ok x.1 x.2).1⟩,
      (tag (ok x.1 x.2).2.1 (ok x.1 x.2).2.2.1,tag (ok x.1 x.2).2.1 (ok x.1 x.2).2.2.2),
      ⟨(j x.1).val - (i x.1).val - t - 1,by have := lt x.1; have := le x.1; omega⟩)
  have one : Function.Injective code := by
    rintro ⟨a,u⟩ ⟨b,v⟩ e
    have hw : a.val ∘ Equiv.swap (i a) (f a u) = b.val ∘ Equiv.swap (i b) (f b v) :=
      congrArg (fun z => z.1.val) e
    have hs := congrArg (fun w => high w L) hw
    have he : f a u = f b v := recover (hs := (ok a u).2.1) (ht := (ok b v).2.1)
      hs (congrArg (fun z => z.2.1.1) e)
    have hj : j a = j b := recover (hs := (ok a u).2.1) (ht := (ok b v).2.1)
      hs (congrArg (fun z => z.2.1.2) e)
    have ht : (j a).val - (i a).val - t - 1 = (j b).val - (i b).val - t - 1 :=
      congrArg (fun z => z.2.2.val) e
    have hi : i a = i b := by
      have := lt a
      have := lt b
      exact Fin.ext (by omega)
    rw [he,hi] at hw
    have hab : a = b := by
      apply Subtype.ext
      funext r
      simpa only [Function.comp_apply,Equiv.swap_apply_self] using
        congrFun hw (Equiv.swap (i b) (f b v) r)
    subst b
    exact Prod.ext rfl (inj a he)
  simpa only [Nat.card_prod,Nat.card_fin,Nat.card_eq_finsetCard,sq,Nat.mul_assoc] using
    Nat.card_le_card_of_injective code one

end Swap
