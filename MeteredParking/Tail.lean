module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset
namespace Tail


/-- Exponential generating weight of words counted by visits to a fixed set of sites. -/
theorem moment (h N : ℕ) (I : Finset (Fin N)) (u : ℝ) :
    (∑ a : Fin h → Fin N, Real.exp (u * ((univ.filter fun i => a i ∈ I).card : ℝ))) =
      ((N : ℝ) + (I.card : ℝ) * (Real.exp u - 1)) ^ h := by
  let w := fun j : Fin N => if j ∈ I then Real.exp u else 1
  have hs : (∑ j, w j) = (N : ℝ) + I.card * (Real.exp u - 1) := by
    have hw (j : Fin N) : w j = 1 + (if j ∈ I then Real.exp u - 1 else 0) := by
      unfold w
      split <;> ring
    simp_rw [hw]
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ,
      Fintype.card_fin, mul_one]
  have he (a : Fin h → Fin N) :
      Real.exp (u * ((univ.filter fun i => a i ∈ I).card : ℝ)) = ∏ i, w (a i) := by
    rw [mul_comm, Real.exp_natCast_mul, ← prod_const, prod_filter]
  simp_rw [he]
  have hp := Fintype.prod_sum (κ := fun _ : Fin h => Fin N) (fun _ j => w j)
  rw [← hp, prod_const, card_univ, Fintype.card_fin, hs]

/-- Chernoff bound in cardinality form. The test set need not be contiguous. -/
theorem bound (h N L : ℕ) (hN : 0 < N) (I : Finset (Fin N)) (hI : I.card = L)
    (u d : ℝ) (hu : 0 < u) :
    (#{a : Fin h → Fin N | d < ((univ.filter fun i => a i ∈ I).card : ℝ)} : ℝ) ≤
      (N : ℝ)^h * Real.exp ((Real.exp u - 1)*h*L/N - u*d) := by
  let T := univ.filter (fun a : Fin h → Fin N => d < ((univ.filter fun i => a i ∈ I).card : ℝ))
  let X := fun a : Fin h → Fin N => ((univ.filter fun i => a i ∈ I).card : ℝ)
  let q := (Real.exp u - 1) * L / (N : ℝ)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp : 0 ≤ (N : ℝ) + L * (Real.exp u - 1) := by
    have h1 : 1 ≤ Real.exp u := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr hu.le
    exact add_nonneg hN'.le (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1))
  have hq : (N : ℝ) + L * (Real.exp u - 1) ≤ N * Real.exp q := by
    calc
      _ = (N : ℝ) * (q + 1) := by
        unfold q
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp q) hN'.le
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  calc
    (T.card : ℝ) * Real.exp (u*d) = ∑ _a ∈ T, Real.exp (u*d) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ T, Real.exp (u * X a) := by
      apply sum_le_sum
      intro a ha
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_of_lt (mem_filter.mp ha).2) hu.le)
    _ ≤ ∑ a, Real.exp (u * X a) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Real.exp_nonneg _)
    _ = ((N : ℝ) + L * (Real.exp u - 1)) ^ h := by
      unfold X
      rw [moment, hI]
    _ ≤ ((N : ℝ) * Real.exp q) ^ h := pow_le_pow_left₀ hp hq h
    _ = _ := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      congr 2
      unfold q
      ring


/-- A choice of Laplace parameter uniform across all intervals. -/
noncomputable def rate (u : ℕ) : ℝ := 1 / (2 * ((u : ℝ) + 1))

noncomputable def gamma (u A : ℕ) : ℝ := rate u / ((u : ℝ) * A)

theorem rate_pos (u : ℕ) : 0 < rate u := by
  unfold rate
  positivity

theorem gamma_pos {u A : ℕ} (hu : 0 < u) (hA : 0 < A) : 0 < gamma u A := by
  unfold gamma rate
  positivity

private theorem exp_rate (u : ℕ) : Real.exp (rate u) - 1 ≤ 1 / (2 * (u : ℝ) + 1) := by
  have hq := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-rate u))
    (Real.exp_nonneg (rate u))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hq
  apply (le_div_iff₀ (by positivity : 0 < 2 * (u : ℝ) + 1)).mpr
  have h' := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2 * ((u : ℝ) + 1) by positivity)
  have he : 2 * ((u : ℝ) + 1) * rate u = 1 := by
    unfold rate
    field_simp
  linarith [congrArg (fun z => z * Real.exp (rate u)) he]

/-- The exponential tail exponent separates the interval length and its slack. -/
theorem coefficient (u A N h : ℕ) (hu : 0 < u) (hA : 2*u+1 ≤ A)
    (hN : 0 < N) (hh : (u+1)*h ≤ N) (L d : ℕ) :
    (Real.exp (rate u)-1)*h*L/N - rate u * (((A : ℝ)*L + d) / ((A : ℝ)*u)) ≤
      -(gamma u A) * ((L : ℝ)+d) := by
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hA' : (0 : ℝ) < A := Nat.cast_pos.mpr (by omega)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hA₁ : 2 * (u : ℝ) + 1 ≤ A := by exact_mod_cast hA
  have hh₁ : ((u : ℝ) + 1) * h ≤ N := by exact_mod_cast hh
  have hr : (h : ℝ) / N ≤ 1 / ((u : ℝ) + 1) := by
    apply (div_le_div_iff₀ hN' (by positivity)).mpr
    rw [one_mul, mul_comm]
    exact hh₁
  calc
    _ = (Real.exp (rate u)-1)*((h : ℝ)/N)*L -
        rate u * (((A : ℝ)*L + d) / ((A : ℝ)*u)) := by ring
    _ ≤ (1 / (2 * (u : ℝ) + 1)) * (1 / ((u : ℝ) + 1)) * L -
        rate u * (((A : ℝ)*L + d) / ((A : ℝ)*u)) := by
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (exp_rate u) hr (by positivity) (by positivity)) (by positivity)) _
    _ ≤ _ := by
      unfold gamma rate
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hA₁ (Nat.cast_nonneg (α := ℝ) L)]


/-- Word count for violating the integer interval constraint in a single block. -/
theorem violation_bound (u A N h : ℕ) (hu : 0 < u) (hA : 2*u+1 ≤ A)
    (hN : 0 < N) (hh : (u+1)*h ≤ N) (L d : ℕ) (I : Finset (Fin N)) (hI : I.card ≤ L) :
    (#{a : Fin h → Fin N | A*L+d < A*u*(univ.filter fun i => a i ∈ I).card} : ℝ) ≤
      (N : ℝ)^h * Real.exp (-(gamma u A) * ((L : ℝ)+d)) := by
  have hA' : 0 < A := by omega
  have hm : (0 : ℝ) < (A : ℝ) * u := by positivity
  have he (a : Fin h → Fin N) :
      A*L+d < A*u*(univ.filter fun i => a i ∈ I).card ↔
      ((A : ℝ)*L + d) / ((A : ℝ)*u) < ((univ.filter fun i => a i ∈ I).card : ℝ) := by
    rw [div_lt_iff₀ hm, mul_comm _ ((A : ℝ)*u)]
    exact_mod_cast Iff.rfl
  simp_rw [he]
  refine (bound h N I.card hN I rfl (rate u) _ (rate_pos u)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  refine le_trans ?_ (coefficient u A N h hu hA hN hh L d)
  have he : 0 ≤ Real.exp (rate u) - 1 := by
    apply sub_nonneg.mpr
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (rate_pos u).le
  exact sub_le_sub_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hI) (mul_nonneg he (Nat.cast_nonneg _)))
    (Nat.cast_nonneg _)) _

end Tail
