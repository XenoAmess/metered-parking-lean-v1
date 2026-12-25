module

public import MeteredParking.Pairs
public import MeteredParking.Screen

@[expose] public section

namespace Small

private theorem weighted {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * (y / (x+1)) ≤ y := calc
  _ ≤ (x+1) * (y / (x+1)) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (by positivity)
  _ = _ := mul_div_cancel₀ _ (by positivity)

private theorem close {ε δ : ℝ} {L m n t s M : ℕ} (hd : 0 < δ)
    (hδ : ((M:ℝ)*L^2)*δ ≤ ε) (hn : 0 < n) (hm : m ≤ M*n)
    (hs : (s:ℝ) ≤ (t:ℝ)+δ*n) :
    ((Pairs.bad m n t s L).card:ℝ) ≤ (n:ℝ)^m * ε := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hl : ((s-t:ℕ):ℝ) ≤ δ*n := by
    by_cases h : t ≤ s
    · rw [Nat.cast_sub h]
      linarith
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    positivity
  have hm' : (m:ℝ) ≤ M*(n:ℝ) := by exact_mod_cast hm
  apply le_of_mul_le_mul_right _ (pow_pos hN 2)
  calc
    _ ≤ (n:ℝ)^m * m * ((s-t:ℕ):ℝ) * L^2 := by exact_mod_cast Pairs.bound m n t s L
    _ ≤ (n:ℝ)^m * (M*(n:ℝ)) * (δ*n) * L^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hm' (by positivity)) hl
          (by positivity) (by positivity)) (by positivity)
    _ = (n:ℝ)^m * (((M:ℝ)*L^2)*δ) * n^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (by positivity))
      (by positivity)

/-- Choose the number of cuts, the width inspected at each cut, then a meter gap.
None of the three choices depends on street size or the word length. -/
theorem choose (K B M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ J W : ℕ, ∃ δ : ℝ, 0 < δ ∧ Screen.loss K B M ^ J ≤ ε ∧
      (J:ℝ) * (↑(8*(K+2+1)*M : ℕ) : ℝ) *
        (Metered.ratio K ^ W / (1-Metered.ratio K)^2) ≤ ε ∧
      ∀ m n t s : ℕ, 0 < n → m ≤ M*n → (s:ℝ) ≤ (t:ℝ)+δ*n →
        ((Pairs.bad m n t s (J*W)).card:ℝ) ≤ (n:ℝ)^m * ε := by
  obtain ⟨J,hJ⟩ := exists_pow_lt_of_lt_one he (Screen.below K B M)
  let x := (J:ℝ) * (↑(8*(K+2+1)*M : ℕ) : ℝ)
  let r := Metered.ratio K
  have hx : 0 ≤ x := by unfold x; positivity
  have hr : 0 < (1-r)^2 := pow_pos (sub_pos.mpr (Metered.ratio_lt K)) 2
  obtain ⟨W,hW⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε / (x+1) * (1-r)^2 by positivity) (Metered.ratio_lt K)
  let z := (M:ℝ) * (↑(J*W:ℕ):ℝ)^2
  have hz : 0 ≤ z := by unfold z; positivity
  have hd : 0 < ε / (z+1) := by positivity
  refine ⟨J,W,_,hd,hJ.le,?_,fun m n t s hn hm hs => close hd (weighted hz he.le) hn hm hs⟩
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr hW.le) hx).trans (weighted hx he.le)

end Small
