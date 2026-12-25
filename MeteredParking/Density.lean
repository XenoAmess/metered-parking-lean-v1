module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Density

theorem choose_size {α : ℝ} {K B n t : ℕ}
    (hK : 5 < ((K+3 : ℕ) : ℝ)*(1-α))
    (hn : 2*(K+3)*(B+K+3) ≤ n) (ht : (t:ℝ) ≤ α*n) :
    ∃ h : ℕ, 0 < h ∧ B < n ∧ (K+2+1)*h ≤ n-B ∧
      n ≤ 4*(K+2+1)*h ∧ t+h ≤ K*h := by
  let D := K+3
  let h := (n-B)/D
  have hD : 0 < D := by unfold D; omega
  have hbig : 2*(D*(B+D)) ≤ n := by
    simpa only [D, ← Nat.add_assoc, ← Nat.mul_assoc] using hn
  have hfit := Nat.le_mul_of_pos_left (B+D) hD
  have hB : B < n := by omega
  have hp : 0 < h := Nat.div_pos (by omega) hD
  have hu : D*h ≤ n-B := Nat.mul_div_le _ _
  have hl : n ≤ D*h + (B+D) := by
    have aux : n-B < h*D + D := Nat.lt_div_mul_add hD
    rw [Nat.mul_comm h D] at aux
    omega
  refine ⟨h, hp, hB, hu, ?_, ?_⟩
  · change n ≤ 4*D*h
    rw [Nat.mul_assoc]
    omega
  have hden : D*t + 5*n ≤ D*n := by
    have he : (D:ℝ)*t + 5*(n:ℝ) ≤ (D:ℝ)*n := by
      have hm := mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg (α:=ℝ) n)
      have he := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) D)
      change 5 * (n:ℝ) ≤ (D:ℝ)*(1-α)*n at hm
      linarith
    exact_mod_cast he
  have hl' := Nat.mul_le_mul_left D hl
  rw [Nat.mul_add] at hl'
  have hp' : t + 4*h ≤ D*h := by
    apply Nat.le_of_mul_le_mul_left _ hD
    rw [Nat.mul_add, Nat.mul_left_comm D 4 h]
    omega
  unfold D at hp'
  rw [Nat.add_mul] at hp'
  omega

theorem choose_threshold {α : ℝ} (hα : α < 1) (z : ℝ) (hz : 0 < z) :
    ∃ β : ℝ, α < β ∧ β < 1 ∧ ∀ n s : ℕ, β*n ≤ (s:ℝ) → s < n →
      ((n-s : ℕ) : ℝ)*z < (n:ℝ) := by
  have hr : 1 - 1/z < 1 := sub_lt_self _ (by positivity)
  obtain ⟨β, hlow, hhigh⟩ := exists_between (max_lt hα hr)
  have hβ : 1 - 1/z < β := lt_of_le_of_lt (le_max_right _ _) hlow
  refine ⟨β, lt_of_le_of_lt (le_max_left _ _) hlow, hhigh, ?_⟩
  intro n s hns hs
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Nat.cast_sub hs.le]
  calc
    ((n:ℝ)-s)*z ≤ ((1-β)*n)*z := mul_le_mul_of_nonneg_right (by linarith) hz.le
    _ < ((1/z)*n)*z := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hn) hz
    _ = n := by rw [mul_right_comm, div_mul_cancel₀ _ hz.ne', one_mul]

/-- Fix the shorter meter's density first. The exclusion width can then be
chosen as a function of K, before choosing the longer meter's density. -/
theorem parameters (α : ℝ) (hα : 0 < α) (hα' : α < 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ B : ℕ, ∃ β : ℝ, α < β ∧ β < 1 ∧
      ∃ n₀ : ℕ, ∀ n t s : ℕ, n₀ ≤ n → (t:ℝ) ≤ α*n → β*n ≤ (s:ℝ) → s < n →
        ∃ h : ℕ, 0 < h ∧ B < n ∧ (K+2+1)*h ≤ n-B ∧ n ≤ 4*(K+2+1)*h ∧
          t+h ≤ K*h ∧ ((n-s : ℕ) : ℝ)*Real.exp (1+8*(((K+2 : ℕ) : ℝ)+1)*((B:ℝ)+1)) < (n:ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (5 / (1-α))
  have H : 5 < (K:ℝ)*(1-α) := (div_lt_iff₀ (by linarith)).mp hK
  have hp : 0 < K := by
    have hc : (K:ℝ)*(1-α) ≤ (K:ℝ)*1 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hα.le) (by positivity)
    exact_mod_cast (show 0 < (K:ℝ) by linarith)
  have hD : 5 < ((K+3 : ℕ) : ℝ)*(1-α) := by
    push_cast
    linarith
  refine ⟨K, hp, ?_⟩
  intro B
  let L := 1+8*(((K+2 : ℕ) : ℝ)+1)*((B:ℝ)+1)
  obtain ⟨β, hb, hb', hgap⟩ := choose_threshold hα' (Real.exp L) (Real.exp_pos L)
  refine ⟨β, hb, hb', 2*(K+3)*(B+K+3), ?_⟩
  intro n t s hn ht hβ hs
  obtain ⟨h, a,b,c,d,e⟩ := choose_size hD hn ht
  exact ⟨h,a,b,c,d,e,hgap n s hβ hs⟩

end Density
