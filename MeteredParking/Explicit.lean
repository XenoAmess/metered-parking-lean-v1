module

public import MeteredParking.Difference

@[expose] public section

namespace Explicit
open Markers Shield

variable {D M n m q s d N B : ℕ} {C : ℝ}

/-- The constant in the four-marker construction. -/
noncomputable def c₀ (D M : ℕ) (C : ℝ) : ℝ :=
  ((2:ℝ) * D)^(-4:ℤ) * Real.exp (-2*(M:ℝ)*C-4*M)

/-- Uniform survival on a street with at least B sites. -/
def Survival (D B : ℕ) (C : ℝ) : Prop :=
  ∀ n s m : ℕ, B ≤ n → (s:ℝ) ≤ (1-1/(D:ℝ))*n → 0 < m →
    (n:ℝ)^m ≤ (total m n s:ℝ) * Real.exp (C * (m:ℝ)/n)

theorem exists_survival (hd : 2 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℕ, Survival D B C := by
  have hp : (1:ℝ) < D := by exact_mod_cast hd
  have hp' : (0:ℝ) < D := by linarith
  have ha : 0 < 1-1/(D:ℝ) := by
    rw [sub_pos,div_lt_iff₀ hp',one_mul]
    exact hp
  exact Metered.safe_lower ha (sub_lt_self _ (by positivity))

theorem constant_eq (D M : ℕ) (C : ℝ) : c₀ D M C = (GapCost.cost C D M)⁻¹ := by
  rw [c₀, GapCost.cost, mul_inv, ← Real.exp_neg]
  rw [show (-4:ℤ) = -((4:ℕ):ℤ) by decide, zpow_neg, zpow_natCast]
  congr 2
  ring

theorem constant_pos (hd : 2 ≤ D) (M : ℕ) (C : ℝ) : 0 < c₀ D M C := by
  have hp : 0 < D := by omega
  rw [constant_eq, GapCost.cost]
  positivity

private theorem setup (hd : 2 ≤ D) (surv : Survival D B C)
    (hn : B+2*D ≤ N+2) (hs : s+4*((N+2)/D) ≤ N+2) (hm : 0 < m) :
    2 ≤ N ∧ 0 < (N+2)/D ∧ N+2 ≤ 2*D*((N+2)/D) ∧
      (N:ℝ)^m ≤ (total m N s:ℝ) * Real.exp (C * (m:ℝ)/N) := by
  have hp : 0 < D := by omega
  have hd' : (0:ℝ) < D := Nat.cast_pos.mpr hp
  have hpos := Nat.div_pos (show D ≤ N+2 by omega) hp
  have hround : N+2 ≤ 2*D*((N+2)/D) := by
    have hv := Nat.lt_div_mul_add (a:=N+2) hp
    have hlow := Nat.le_mul_of_pos_right D hpos
    rw [Nat.mul_comm ((N+2)/D)] at hv
    rw [Nat.mul_assoc]
    omega
  refine ⟨by omega,hpos,hround,surv N s m (by omega) ?_ hm⟩
  have hz : N ≤ (N-s)*D := calc
    _ ≤ 2*D*((N+2)/D) := by omega
    _ = (2*((N+2)/D))*D := by ring
    _ ≤ (N-s)*D := Nat.mul_le_mul_right _ (by omega)
  have hz' : (N:ℝ) ≤ ((N:ℝ)-s)*D := by
    rw [← Nat.cast_sub (by omega : s ≤ N)]
    exact_mod_cast hz
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul,le_sub_comm,div_le_iff₀ hd']
  exact hz'

/-- The threshold B+2D works for every admissible choice of the survival constant. -/
theorem four (hd : 2 ≤ D) (hc : 0 < C) (surv : Survival D B C)
    (hn : B+2*D ≤ n) (hm : m ≤ M*n)
    (hs : s+4*(n/D) ≤ n) (hq : s+6*(n/D) ≤ 2*q)
    (hqs : q+4*(n/D) ≤ s) (hms : q+s+5*(n/D) ≤ m) :
    c₀ D M C * (n:ℝ)^m ≤ (gap m n q s:ℝ) := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have hp := Nat.div_pos (show D ≤ N+2 by omega) (show 0 < D by omega)
  obtain ⟨hN,hpos,hround,hsmall⟩ := setup hd surv hn hs (show 0 < m by omega)
  have hk : 0 < GapCost.cost C D M := by
    have hh : 0 < D := by omega
    unfold GapCost.cost
    positivity
  rw [constant_eq, inv_mul_eq_div, div_le_iff₀ hk, Nat.cast_add, Nat.cast_ofNat]
  exact GapCost.lower hm hN hround hc hsmall (Markers.lower hpos hq hqs hms)

/-- Keep the exact factor exp(4M) for changing the street size by two. -/
private theorem shift {X : ℕ} (hm : m ≤ M*(N+2)) (hn : 2 ≤ N) (hc : 0 < C)
    (small : (N:ℝ)^m ≤ (X:ℝ)*Real.exp (C * (m:ℝ) / N)) :
    ((N:ℝ)+2)^m ≤ (X:ℝ) * Real.exp (2*M*C+4*M) := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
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
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)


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

private theorem convert_width {X Y w : ℕ}
    (hd : 2 ≤ D) (hm : m ≤ M*(N+2)) (hn : 2 ≤ N)
    (hr : N+2 ≤ 2*D*d) (hd' : d ≤ N+2) (hc : 0 < C)
    (small : (N:ℝ)^m ≤ (X:ℝ)*Real.exp (C * (m:ℝ) / N))
    (inj : w*d^3 * X ≤ Y * N^4) :
    c₀ D M C * ((w:ℝ)/((N:ℝ)+2)) * ((N:ℝ)+2)^m ≤ (Y:ℝ) := by
  have hk : 0 < GapCost.cost C D M := by
    have hh : 0 < D := by omega
    unfold GapCost.cost
    positivity
  have hX : (w:ℝ)*X ≤ (Y:ℝ) * ((N:ℝ)+2) * ((2:ℝ)*D)^4 := by
    exact_mod_cast width_cost hn hr hd' inj
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
      mul_assoc, constant_eq, inv_mul_eq_div, div_le_iff₀ hk]
  calc
    _ ≤ (w:ℝ) * ((X:ℝ)*Real.exp (2*M*C+4*M)) :=
      mul_le_mul_of_nonneg_left (shift hm hn hc small) (by positivity)
    _ = (w:ℝ)*X * Real.exp (2*M*C+4*M) := by ring
    _ ≤ (Y:ℝ) * ((N:ℝ)+2) * ((2:ℝ)*D)^4 * Real.exp (2*M*C+4*M) :=
      mul_le_mul_of_nonneg_right hX (Real.exp_nonneg _)
    _ = _ := by rw [GapCost.cost, mul_assoc]

/-- Both directions share the four-marker constant, even at separation one. -/
theorem both {t : ℕ} (hd : 2 ≤ D) (hc : 0 < C) (surv : Survival D B C)
    (hn : B+2*D ≤ n) (hm : m ≤ M*n)
    (ht : 10*(n/D) ≤ t) (hs : s+4*(n/D) ≤ n) (hts : t < s)
    (hw : s ≤ t+(n/D)) (hms : 2*t+10*(n/D) ≤ m) :
    c₀ D M C * (((s-t:ℕ):ℝ)/n) * (n:ℝ)^m ≤ (gap m n t s:ℝ) ∧
    c₀ D M C * (((s-t:ℕ):ℝ)/n) * (n:ℝ)^m ≤ (gap m n s t:ℝ) := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have hp := Nat.div_pos (show D ≤ N+2 by omega) (show 0 < D by omega)
  obtain ⟨hN,hpos,hround,hsmall⟩ := setup hd surv hn hs (show 0 < m by omega)
  rw [Nat.cast_add, Nat.cast_ofNat]
  have hdle := Nat.div_le_self (N+2) D
  exact ⟨convert_width hd hm hN hround hdle hc hsmall (Markers.thin hpos ht hts hw hms),
    convert_width hd hm hN hround hdle hc hsmall (Markers.thin_rev hpos ht hts hw hms)⟩

end Explicit
