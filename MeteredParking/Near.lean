module

public import MeteredParking.Difference
public import MeteredParking.Stability

@[expose] public section

namespace Near
open Shield WordModel Markers Difference Stability

variable {ε : ℝ}

/-- Even one-sided simultaneous comparisons reverse near the diagonal.
All the constants are independent of the two meters and of the length. -/
theorem obstruction (he : 0 < ε) (he' : ε < 1) (M : ℕ) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n m t s : ℕ, n₀ ≤ n → m ≤ M*n →
      ε*n ≤ (t:ℝ) → t ≤ s → (s:ℝ)+ε*n ≤ n → (s:ℝ) ≤ t+δ*n →
      (3*(s:ℝ)+2*ε*n ≤ 2*(m:ℝ) →
        (common m n t:ℝ) + (n:ℝ)^m*c ≤ count m n s) ∧
      (2*(t:ℝ)+ε*n ≤ m →
        (count m n t:ℝ) + (n:ℝ)^m*c ≤ possible m n s) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (max (1:ℝ) (20/ε))
  have hd : 2 ≤ D := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hD : (1:ℝ)<D)
  have hl : 20 < (D:ℝ)*ε :=
    (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hD)
  obtain ⟨K,hk,n₀,_,large⟩ := positive hd M
  let c := 1 / K / 2
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨δ,hδ,N,hstable⟩ :=
    stable (by linarith : 0 < 1-ε) (by linarith) M hc
  refine ⟨δ,c,hδ,hc,n₀+D+N,?_⟩
  intro n m t s hn hm ht le hs hts
  let d := n / D
  have hdpos : 0 < d := Nat.div_pos (by omega) (by omega)
  have hn0 : n₀ ≤ n := by omega
  have hdensity : 20*(d:ℝ) ≤ ε*n := calc
    _ ≤ ((D:ℝ)*ε)*d := mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg _)
    _ = ε*((D:ℝ)*d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_div_le n D) he.le
  have a : 20*d ≤ t := by exact_mod_cast hdensity.trans ht
  have b : s+20*d ≤ n := by exact_mod_cast (show (s:ℝ)+20*d ≤ n by linarith)
  have ch := hstable n m t s (by omega) hm (by linarith) hts
  have frac (u v : ℕ) (hv : Spread m n u v d) :
      2*((n:ℝ)^m*c) ≤ (gap m n u v:ℝ) := by
    rw [show 2*((n:ℝ)^m*c) = (n:ℝ)^m / K by unfold c; ring]
    exact large n m u v hn0 hm hv
  constructor
  · intro len
    have long : 3*s+18*d ≤ 2*m := by
      exact_mod_cast (show 3*(s:ℝ)+18*d ≤ 2*(m:ℝ) by
        linarith [Nat.cast_nonneg (α:=ℝ) d])
    let q := s/2+4*d
    have sp : Spread m n q s d := by unfold Spread q; omega
    have drop := Nat.cast_le (α:=ℝ) |>.mpr (common_drop le m n)
    have diff := Nat.cast_le (α:=ℝ) |>.mpr (missing m n (show q ≤ s by unfold q; omega))
    rw [Nat.cast_add] at drop diff
    linarith only [drop,diff,frac q s sp,ch]
  · intro len
    have long : 2*t+9*d ≤ m := by
      exact_mod_cast (show 2*(t:ℝ)+9*d ≤ m by linarith [Nat.cast_nonneg (α:=ℝ) d])
    have sp : Spread m n t (t+4*d) d := by unfold Spread; omega
    have drop := Nat.cast_le (α:=ℝ) |>.mpr (possible_drop le m n)
    have diff := Nat.cast_le (α:=ℝ) |>.mpr (extra m n (show t ≤ t+4*d by omega))
    rw [Nat.cast_add] at drop diff
    linarith only [drop,diff,frac t (t+4*d) sp,ch]

end Near
