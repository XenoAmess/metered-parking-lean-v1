module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Negative
open Finset
variable {m n : ℕ}

def Up (A : Finset (Fin m → Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ w ∈ A, ∀ v : Fin m → Fin n, (∀ i, w i ∈ I → v i = w i) → v ∈ A

private def cons (x : Fin n) (w : Fin m → Fin n) : Fin (m+1) → Fin n :=
  Fin.cons (α := fun _ => Fin n) x w

private def slice (A : Finset (Fin (m+1) → Fin n)) (x : Fin n) :=
  univ.filter fun w : Fin m → Fin n => cons x w ∈ A

private lemma split_card (A : Finset (Fin (m+1) → Fin n)) :
    A.card = ∑ x, (slice A x).card := by
  have map : Set.MapsTo (fun w : Fin (m+1) → Fin n => w 0) A (univ : Finset (Fin n)) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise map]
  apply sum_congr rfl
  intro x _
  symm
  apply card_bij (fun w _ => cons x w)
  · intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).2, by simp [cons]⟩
  · intro w _ v _ he
    funext i
    simpa [cons] using congrFun he i.succ
  · intro w hw
    obtain ⟨hwA, rfl⟩ := mem_filter.mp hw
    have e : cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
    exact ⟨Fin.tail w, mem_filter.mpr ⟨mem_univ _, by simpa only [e] using hwA⟩, e⟩

private lemma up_slice {A : Finset (Fin (m+1) → Fin n)} {I : Finset (Fin n)}
    (ha : Up A I) (x : Fin n) : Up (slice A x) I := by
  intro w hw v h
  refine mem_filter.mpr ⟨mem_univ _, ha _ (mem_filter.mp hw).2 _ ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simp [cons]
  | succ j => simpa [cons] using h j

private lemma minimal {A : Finset (Fin (m+1) → Fin n)} {I : Finset (Fin n)}
    (ha : Up A I) {x : Fin n} (hx : x ∉ I) (y : Fin n) :
    (slice A x).card ≤ (slice A y).card := by
  apply card_le_card
  intro w hw
  refine mem_filter.mpr ⟨mem_univ _, ha _ (mem_filter.mp hw).2 _ ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simp [cons, hx]
  | succ j => simp [cons]

private lemma cross {a b c d : ℕ} (hab : a ≤ b) (hdc : d ≤ c) :
    a*c + b*d ≤ a*d + b*c := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hdc
  linarith [Nat.zero_le (u*v)]

private lemma pair {A B : Finset (Fin (m+1) → Fin n)} {I J : Finset (Fin n)}
    (ha : Up A I) (hb : Up B J) (dis : Disjoint I J) (x y : Fin n) :
    (slice A x).card * (slice B x).card + (slice A y).card * (slice B y).card ≤
    (slice A x).card * (slice B y).card + (slice A y).card * (slice B x).card := by
  by_cases hx : x ∈ I
  · by_cases hy : y ∈ I
    · rw [le_antisymm (minimal hb (disjoint_left.mp dis hx) y)
          (minimal hb (disjoint_left.mp dis hy) x)]
    · have le := cross (minimal ha hy x) (minimal hb (disjoint_left.mp dis hx) y)
      omega
  · by_cases hy : y ∈ J
    · rw [le_antisymm (minimal ha hx y) (minimal ha (disjoint_left.mp dis.symm hy) x),
          add_comm]
    · exact cross (minimal ha hx y) (minimal hb hy x)

private lemma rearrange (a b : Fin n → ℕ)
    (opposite : ∀ x y, a x * b x + a y * b y ≤ a x * b y + a y * b x) :
    (∑ x, a x * b x) * n ≤ (∑ x, a x) * ∑ y, b y := by
  have le : (∑ x, ∑ y, (a x * b x + a y * b y)) ≤
      ∑ x, ∑ y, (a x * b y + a y * b x) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => opposite x y
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    ← mul_sum, ← sum_mul] at le
  linarith

/-- Increasing events supported on disjoint sets of letters are negatively
correlated under the uniform counting measure on words of fixed length. -/
theorem correlation {A B : Finset (Fin m → Fin n)} {I J : Finset (Fin n)}
    (ha : Up A I) (hb : Up B J) (dis : Disjoint I J) :
    (A ∩ B).card * n^m ≤ A.card * B.card := by
  induction m with
  | zero =>
    rw [pow_zero, mul_one]
    by_cases h : B.Nonempty
    · have he := Nat.mul_le_mul_left A.card (show 1 ≤ B.card from card_pos.mpr h)
      rw [mul_one] at he
      exact (card_le_card inter_subset_left).trans he
    · simp [not_nonempty_iff_eq_empty.mp h]
  | succ m ih =>
    have eq (x : Fin n) : slice (A ∩ B) x = slice A x ∩ slice B x := by
      ext w
      simp [slice]
    rw [split_card (A ∩ B), split_card A, split_card B, pow_succ, ← mul_assoc, sum_mul]
    refine le_trans ?_ (rearrange (fun x => (slice A x).card)
      (fun x => (slice B x).card) (pair ha hb dis))
    apply Nat.mul_le_mul_right
    apply sum_le_sum
    intro x _
    rw [eq]
    exact ih (up_slice ha x) (up_slice hb x)

end Negative
