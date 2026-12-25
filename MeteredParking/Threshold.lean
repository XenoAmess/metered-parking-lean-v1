module

public import MeteredParking.Boundary

@[expose] public section

namespace Threshold
open Shield WordModel

variable {ρ η : ℝ}

/-- Uniform neighbourhoods of the two critical densities. In particular, along
any sequence with the specified limits, the positive part of the reversed
count difference divided by the number of words tends to zero. -/
theorem critical (hρ : 0 < ρ) (hρ' : ρ < 1) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n m t : ℕ, n₀ ≤ n →
      |(t:ℝ)/n - ρ| ≤ δ →
      ((m:ℝ)/n ≤ 3*ρ/2 + δ →
        (possible m n (t+1):ℝ) ≤ (common m n t:ℝ) + (n:ℝ)^m*η) ∧
      ((m:ℝ)/n ≤ 2*ρ + δ →
        (possible m n (t+1):ℝ) ≤ (count m n t:ℝ) + (n:ℝ)^m*η) := by
  obtain ⟨ξ,hξ,N,bound⟩ := Metered.boundary
    (by linarith : 0 < (1-ρ)/2) (by linarith) hη 3
  let δ := min (ξ/3) ((1-ρ)/4)
  have hd : 0 < δ := lt_min (by positivity) (by linarith)
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
  refine ⟨δ,hd,N+k+1,by omega,?_⟩
  intro n m t hn ht
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have one : 1 < (n:ℝ)*δ := (div_lt_iff₀ hd).mp
    (hk.trans_le (Nat.cast_le.mpr (by omega : k ≤ n)))
  have d₁ := mul_le_mul_of_nonneg_right
    (show δ ≤ ξ/3 from min_le_left _ _) pn.le
  have d₂ := mul_le_mul_of_nonneg_right
    (show δ ≤ (1-ρ)/4 from min_le_right _ _) pn.le
  have ρn := mul_lt_mul_of_pos_right hρ' pn
  obtain ⟨a,b⟩ := abs_le.mp ht
  have l := (le_div_iff₀ pn).mp (le_sub_iff_add_le.mp a)
  have u := (div_le_iff₀ pn).mp (sub_le_iff_le_add.mp b)
  have upper : (((t+1:ℕ):ℝ)) + (1-ρ)/2*n ≤ n := by push_cast; linarith
  have finish := fun hm : m ≤ 3*n =>
    bound n m t (t+1) (by omega) hm (by omega) upper
  constructor
  · intro h
    have h' := (div_le_iff₀ pn).mp h
    have hm : m ≤ 3*n := by exact_mod_cast (show (m:ℝ) ≤ 3*n by linarith)
    apply (finish hm).1
    push_cast
    linarith
  · intro h
    have h' := (div_le_iff₀ pn).mp h
    have hm : m ≤ 3*n := by exact_mod_cast (show (m:ℝ) ≤ 3*n by linarith)
    apply (finish hm).2
    push_cast
    linarith

/-- A fixed margin below either threshold suffices for actual set inclusion. -/
theorem below (hη : 0 < η) {n m t : ℕ} (hn : 0 < n)
    (ht : |(t:ℝ)/n - ρ| ≤ η/2) :
    ((m:ℝ)/n ≤ 3*ρ/2 - η →
      ∀ a : Fin m → Fin n, SomeLong (t+1) a → Every t a) ∧
    ((m:ℝ)/n ≤ 2*ρ - η →
      ∀ a : Fin m → Fin n, SomeLong (t+1) a → Success t a) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have lo := (le_div_iff₀ hp).mp (le_sub_iff_add_le.mp (abs_le.mp ht).1)
  have pos := mul_pos hη hp
  constructor
  · intro h _ hw
    have h' := (div_le_iff₀ hp).mp h
    have hm : 2*m ≤ 3*t := by exact_mod_cast (show 2*(m:ℝ) ≤ 3*t by linarith)
    exact Metered.short_common (by omega) (by omega) hw
  · intro h _ hw
    have h' := (div_le_iff₀ hp).mp h
    have hm : m ≤ 2*t := by exact_mod_cast (show (m:ℝ) ≤ 2*t by linarith)
    exact Metered.short_single (by omega) (by omega) hw

/-- Above either critical ratio by a fixed amount the strengthened inequality
reverses with a positive fraction of words, uniformly on a neighbourhood. -/
theorem above (hρ : 0 < ρ) (hρ' : ρ < 1) (hη : 0 < η) (M : ℕ) :
    ∃ ξ c : ℝ, 0 < ξ ∧ 0 < c ∧ ∃ N : ℕ, ∀ n m t : ℕ, N ≤ n → m ≤ M*n →
    |(t:ℝ)/n - ρ| ≤ ξ →
      (3*ρ/2+η ≤ (m:ℝ)/n →
        (common m n t:ℝ)+(n:ℝ)^m*c ≤ count m n (t+1)) ∧
      (2*ρ+η ≤ (m:ℝ)/n →
        (count m n t:ℝ)+(n:ℝ)^m*c ≤ possible m n (t+1)) := by
  let ξ := min (min ρ (1-ρ)) η / 5
  have hp : 0 < ξ := by unfold ξ; exact div_pos (lt_min (lt_min hρ (by linarith)) hη) (by norm_num)
  have h₁ : 5*ξ ≤ ρ := by
    unfold ξ
    linarith [(min_le_left (min ρ (1-ρ)) η).trans (min_le_left _ _)]
  have h₂ : 5*ξ ≤ 1-ρ := by
    unfold ξ
    linarith [(min_le_left (min ρ (1-ρ)) η).trans (min_le_right _ _)]
  have h₃ : 5*ξ ≤ η := by unfold ξ; linarith [min_le_right (min ρ (1-ρ)) η]
  obtain ⟨δ,c,hd,hc,N,all⟩ := Near.obstruction hp (by linarith) M
  obtain ⟨P,hP⟩ := exists_nat_gt (max (1/δ) (1/ξ))
  refine ⟨ξ,c,hp,hc,N+P+1,?_⟩
  intro n m t hn hm ht
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht' := (abs_le.mp ht)
  have low := (le_div_iff₀ pos).mp (le_sub_iff_add_le.mp ht'.1)
  have high := (div_le_iff₀ pos).mp (sub_le_iff_le_add.mp ht'.2)
  have nbig := hP.trans_le (show (P:ℝ) ≤ n by exact_mod_cast (show P ≤ n by omega))
  have h4 := (div_lt_iff₀ hd).mp ((le_max_left _ _).trans_lt nbig)
  have h5 := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt nbig)
  have z₁ := mul_le_mul_of_nonneg_right h₁ pos.le
  have z₂ := mul_le_mul_of_nonneg_right h₂ pos.le
  have z₃ := mul_le_mul_of_nonneg_right h₃ pos.le
  obtain ⟨a,b⟩ := all n m t (t+1) (by omega) hm (by linarith) (by omega)
    (by push_cast; linarith) (by push_cast; linarith)
  constructor
  · intro h
    apply a
    push_cast
    linarith [(le_div_iff₀ pos).mp h]
  · intro h
    exact b (by linarith [(le_div_iff₀ pos).mp h])

end Threshold
