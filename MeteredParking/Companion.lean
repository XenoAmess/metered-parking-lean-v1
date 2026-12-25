module

public import MeteredParking.MainResults

@[expose] public section

namespace Companion
open Finset Metered Shield WordModel
open scoped Classical

variable {m n t s K h B M b : ℕ}

/-- The statement about deletion of arbitrary letters in a block. -/
theorem delete {a : Fin h → Fin n} (good : Admissible a K)
    (f : Fin m → Fin h) (hf : Function.Injective f) : Admissible (a ∘ f) K := by
  intro l x hl hx
  apply le_trans _ (good l x hl hx)
  apply Nat.mul_le_mul_left
  exact card_le_card_of_injOn f
    (fun _ he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩) hf.injOn

/-- The cardinality in Lemma 5, including both constants. -/
theorem admissible (hk : 0 < K) (hb : B < n) (hh : (K+3)*h ≤ n-B)
    (res : Reserve K B) :
    let A := Nat.card {w : Fin h → Fin n // Admissible w K}
    ((↑(n-B:ℕ):ℝ)^h / 2 ≤ (A:ℝ)) ∧
    ((n:ℝ)^h * Real.exp (-((B:ℝ)+1)) ≤ (↑(n-B:ℕ):ℝ)^h / 2) := by
  obtain ⟨E,ok,sz⟩ := allowed (Nat.sub_le n B)
    (half hk (Nat.sub_pos_of_lt hb) hh (Nat.sub_add_cancel hb.le) res)
  let f : E → {w : Fin h → Fin n // Admissible w K} := fun w => ⟨w.val,ok w.val w.property⟩
  have hinj : Function.Injective f := fun _ _ e =>
    Subtype.ext (congrArg (fun w : {w : Fin h → Fin n // Admissible w K} => w.val) e)
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_finsetCard] at hle
  constructor
  · rw [div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast sz.trans (Nat.mul_le_mul_left _ hle)
  · have ht := (Nat.le_mul_of_pos_left h (by omega : 0 < K+3)).trans hh
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    exact Rates.cost_block hb ht

/-- No cut is crossed beyond the street, also with repeated witnesses. -/
theorem crossings {a : Fin m → Fin n} (hh : 0 < h) (ht : t+h ≤ K*h)
    (good : Flux.Good a (fun i => i.val / h) K) :
    Safe t a ∧ ∀ y : Fin m → ℕ, (∀ i, (a i).val ≤ y i) →
    (∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
      ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z) →
    ∀ i x, x ≤ n → 2*(K+2)*(Flux.flow a y t i x).card+x ≤ n := by
  have sp := Flux.span_blocks (m:=m) hh ht
  exact ⟨fun _ h₁ h₂ => Flux.safe good sp h₁ h₂,fun _ h₁ h₂ => Flux.envelope good sp h₁ h₂⟩

/-- Probability of a clear cut with no restriction on the distance inspected. -/
theorem clear (p : Conditions n s h K B) (hm : m ≤ M*n) (hb : b ≤ n) :
    (n:ℝ)^m * Real.exp (-((M:ℝ)*cost K B)) ≤
    ((univ.filter fun a : Fin m → Fin n => Barrier.Clear a h K b).card:ℝ) := by
  have small := Screen.probability p hm hb b
  let S := univ.filter fun a : Fin m → Fin n => Barrier.Clear a h K b
  have le : (univ \ S) ⊆ Screen.crowded m n h K b b := by
    intro a ha
    have no : ¬ Barrier.Clear a h K b := fun ok =>
      (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,ok⟩)
    unfold Barrier.Clear at no
    push Not at no
    obtain ⟨j,l,x,h₁,h₂,h₃⟩ := no
    exact mem_filter.mpr ⟨mem_univ _,j,l,x,h₁,h₂,by omega,h₃⟩
  have len : n^m ≤ (Screen.crowded m n h K b b).card + S.card := by
    have z := card_le_card le
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin] at z
    omega
  have sum : (n:ℝ)^m ≤ ((Screen.crowded m n h K b b).card:ℝ) + (S.card:ℝ) := by
    exact_mod_cast len
  rw [Real.exp_neg, Real.exp_natCast_mul]
  unfold Screen.loss at small
  rw [one_div] at small
  change _ ≤ (S.card:ℝ)
  linarith only [sum,small]

end Companion
