module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace GapCost

/-- Reciprocal of the guaranteed fraction of words in a difference of success sets. -/
noncomputable def cost (C : ℝ) (D M : ℕ) : ℝ :=
  ((2:ℝ)*D)^4 * Real.exp (2*M*C+4*M)

private theorem multiplicity {N d X Y D : ℕ} (hn : 0 < N)
    (hd : N+2 ≤ 2*D*d) (inj : d^4 * X ≤ Y * N^4) : X ≤ Y * (2*D)^4 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn 4)
  calc
    N^4 * X ≤ (2*D*d)^4 * X := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (2*D)^4 * (d^4 * X) := by rw [mul_pow, mul_assoc]
    _ ≤ (2*D)^4 * (Y * N^4) := Nat.mul_le_mul_left _ inj
    _ = N^4 * (Y * (2*D)^4) := by ring

/-- Overwriting four preferences costs a bounded factor, uniformly for m ≤ M(N+2). -/
theorem lower {m N d X Y D M : ℕ} {C : ℝ}
    (hm : m ≤ M*(N+2)) (hn : 2 ≤ N) (hd : N+2 ≤ 2*D*d) (hc : 0 < C)
    (small : (N:ℝ)^m ≤ (X:ℝ)*Real.exp (C * (m:ℝ) / N))
    (inj : d^4 * X ≤ Y * N^4) : ((N:ℝ)+2)^m ≤ (Y:ℝ) * cost C D M := by
  have hp : 0 < N := by omega
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hp
  have hX : (X:ℝ) ≤ Y * ((2:ℝ)*D)^4 := by exact_mod_cast multiplicity hp hd inj
  have hlen : (m:ℝ) ≤ 2*M*(N:ℝ) := by
    have he : m ≤ 2*M*N := calc
      m ≤ M*(2*N) := hm.trans (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
    exact_mod_cast he
  have hs : (N:ℝ)+2 ≤ N * Real.exp (2/(N:ℝ)) := calc
    _ = N * (2/(N:ℝ) + 1) := by rw [mul_add, mul_div_cancel₀ _ hN.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hN.le
  have he : C * (m:ℝ) / N + (m:ℝ) * (2/(N:ℝ)) ≤ 2*M*C+4*M := calc
    _ = (C+2) * (m:ℝ) / N := by ring
    _ ≤ (C+2) * (2*M*(N:ℝ)) / N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by positivity)) hN.le
    _ = _ := by rw [← mul_assoc, mul_div_cancel_right₀ _ hN.ne']; ring
  calc
    _ ≤ ((N:ℝ)*Real.exp (2/(N:ℝ)))^m := pow_le_pow_left₀ (by positivity) hs _
    _ = (N:ℝ)^m * Real.exp ((m:ℝ) * (2/(N:ℝ))) := by rw [mul_pow, Real.exp_natCast_mul]
    _ ≤ ((X:ℝ)*Real.exp (C * (m:ℝ) / N)) * Real.exp ((m:ℝ) * (2/(N:ℝ))) :=
      mul_le_mul_of_nonneg_right small (Real.exp_nonneg _)
    _ = (X:ℝ)*Real.exp (C * (m:ℝ) / N + (m:ℝ) * (2/(N:ℝ))) := by rw [Real.exp_add, mul_assoc]
    _ ≤ ((Y:ℝ) * ((2:ℝ)*D)^4) * Real.exp (2*M*C+4*M) :=
      mul_le_mul hX (Real.exp_le_exp.mpr he) (Real.exp_nonneg _) (by positivity)
    _ = _ := by rw [cost, mul_assoc]

end GapCost
