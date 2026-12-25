module

public import MeteredParking.Survival
public import MeteredParking.GapCost

@[expose] public section

namespace Thin
open Shield

/-- Recover the loss of one free marker from the width of the interval of meters. -/
private theorem width_cost {N d D X Y w : ℕ} (hn : 2 ≤ N)
    (hd : N+2 ≤ 2*D*d) (hd' : d ≤ N+2)
    (inj : w*d^3 * X ≤ Y * N^4) :
    w*X ≤ Y * (N+2) * (2*D)^4 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < N by omega) 4)
  calc
    N^4 * (w*X) ≤ (2*D*d)^4 * (w*X) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (2*D)^4 * (d * (w*d^3 * X)) := by ring
    _ ≤ (2*D)^4 * ((N+2) * (Y * N^4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hd' inj)
    _ = N^4 * (Y * (N+2) * (2*D)^4) := by ring

private theorem transfer {N m d D M X Y w : ℕ} {C : ℝ}
    (hm : m ≤ M*(N+2)) (hn : 2 ≤ N)
    (hd : N+2 ≤ 2*D*d) (hd' : d ≤ N+2) (hc : 0 < C)
    (small : (N:ℝ)^m ≤ (X:ℝ)*Real.exp (C * (m:ℝ) / N))
    (inj : w*d^3 * X ≤ Y * N^4) :
    ((N:ℝ)+2)^m * (w:ℝ) ≤ (Y:ℝ) * ((N:ℝ)+2) * (((2:ℝ)*D)^4 * GapCost.cost C 1 M) := by
  have hX : (w:ℝ)*X ≤ (Y:ℝ) * ((N:ℝ)+2) * ((2:ℝ)*D)^4 := by
    exact_mod_cast width_cost hn hd hd' inj
  have hs := GapCost.lower (X:=X) (Y:=X) (d:=N) (D:=1) hm hn (by omega) hc small
    (le_of_eq (Nat.mul_comm _ _))
  have he : 0 < GapCost.cost C 1 M := by unfold GapCost.cost; positivity
  calc
    _ ≤ (X:ℝ)*GapCost.cost C 1 M * (w:ℝ) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = (w:ℝ)*X * GapCost.cost C 1 M := by ring
    _ ≤ (Y:ℝ) * ((N:ℝ)+2) * ((2:ℝ)*D)^4 * GapCost.cost C 1 M :=
      mul_le_mul_of_nonneg_right hX he.le
    _ = _ := by rw [mul_assoc]


/-- The factor lost by restricting one marker to a short interval is linear
in the inverse relative separation of the meters. -/
theorem lower {ε : ℝ} (he : 0 < ε) (heu : ε < 1) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ,
    ∀ n m q s Y : ℕ, n₀ ≤ n → m ≤ M*n → ε*n ≤ (q:ℝ) → q < s →
      (s:ℝ) ≤ (1-ε)*n → (s:ℝ) ≤ q+δ*n → 2*(q:ℝ)+ε*n ≤ (m:ℝ) →
      (∀ N d : ℕ, n = N+2 → 0 < d → 10*d ≤ q → s ≤ q+d → 2*q+10*d ≤ m →
        (s-q)*d^3 * Shield.total m N s ≤ Y * N^4) →
      (n:ℝ)^m * ((s-q:ℕ):ℝ) ≤ (Y:ℝ) * (n:ℝ) * C := by
  obtain ⟨D,hD⟩ := exists_nat_gt (max (1:ℝ) (20/ε))
  have hd : 2 ≤ D := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hD : (1:ℝ) < D)
  have hDpos : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hl : 20 < (D:ℝ)*ε :=
    (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hD)
  obtain ⟨C,hc,n₀,low⟩ :=
    Metered.safe_lower (by linarith : 0 < 1-ε/2) (by linarith)
  have hk : 0 < GapCost.cost C 1 M := by unfold GapCost.cost; positivity
  refine ⟨((2:ℝ)*D)^4 * GapCost.cost C 1 M,by positivity,
    1/(2*(D:ℝ)),by positivity,n₀+2*D,?_⟩
  intro n m q s Y hn hm hq _hqs hs hstep hlen inj
  let d := n / D
  have hpos : 0 < D := by omega
  have hdpos : 0 < d := Nat.div_pos (by omega) hpos
  have hdle : d ≤ n := Nat.div_le_self _ _
  have hround : n ≤ 2*D*d := by
    have hv := Nat.lt_div_mul_add (a:=n) hpos
    have hlow := Nat.le_mul_of_pos_right D hdpos
    rw [Nat.mul_comm (n/D)] at hv
    rw [Nat.mul_assoc]
    unfold d at *
    omega
  have hdensity : 20*(d:ℝ) ≤ ε*n := calc
    _ ≤ ((D:ℝ)*ε)*d := mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg _)
    _ = ε*((D:ℝ)*d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_div_le n D) he.le
  have hsmall : 10*d ≤ q := by
    exact_mod_cast (show 10*(d:ℝ) ≤ q by linarith [Nat.cast_nonneg (α:=ℝ) d])
  have hlarge : 2*q+10*d ≤ m := by
    exact_mod_cast (show 2*(q:ℝ)+10*d ≤ m by linarith [Nat.cast_nonneg (α:=ℝ) d])
  have hdiff : s ≤ q+d := by
    have hdt : 1/(2*(D:ℝ))*n ≤ d := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm (d:ℝ)]
      exact_mod_cast hround
    exact_mod_cast (show (s:ℝ) ≤ q + (d:ℝ) by linarith)
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have hdens : (s:ℝ) ≤ (1-ε/2)*N := by
    rw [Nat.cast_add, Nat.cast_ofNat] at hdensity hs
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hdpos
    linarith
  have hw := low N s m (by omega) hdens (by omega)
  rw [Nat.cast_add, Nat.cast_ofNat]
  exact transfer hm (by omega) hround hdle hc hw
    (inj N d rfl hdpos hsmall hdiff hlarge)

end Thin
