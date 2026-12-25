module

public import MeteredParking.Near
public import MeteredParking.Sharp

@[expose] public section

namespace MainResults
open WordModel Shield Markers Metered

/-- The same threshold works for both counts, both strictness tests and every length. -/
theorem separated {α L : ℝ} (ha : 0 < α) (hu : α < 1) (hl : 0 < L) :
    ∃ β : ℝ, α < β ∧ β < 1 ∧ ∃ N : ℕ, ∀ n t s m : ℕ, N ≤ n → 0 < m →
      (t:ℝ) ≤ α*n → β*n ≤ (s:ℝ) →
      count m n s ≤ possible m n s ∧ possible m n s ≤ common m n t ∧
      common m n t ≤ count m n t ∧ (possible m n s < common m n t ↔ t+2 ≤ m) ∧
      (count m n s < count m n t ↔ t+2 ≤ m) ∧
      (s+1 < m → (possible m n s:ℝ) * Real.exp L ^ (m/(s+1)) < (common m n t:ℝ)) := by
  obtain ⟨β,h₁,h₂,N,all⟩ := simultaneous ha hu hl
  refine ⟨β,h₁,h₂,N,?_⟩
  intro n t s m hn _ ht hs
  obtain ⟨le,iff,ratio⟩ := all n t s m hn ht hs
  refine ⟨le_possible _ _ _,le,common_le _ _ _,iff,⟨?_,?_⟩,ratio⟩
  · intro h
    by_contra! h'
    have ts : t ≤ s := by
      exact_mod_cast ht.trans ((mul_le_mul_of_nonneg_right h₁.le (Nat.cast_nonneg n)).trans hs)
    exact h.ne (count_initial (by omega) (by omega))
  · exact fun h => (le_possible _ _ _).trans_lt ((iff.mpr h).trans_le (common_le _ _ _))

/-- Both strengthened comparisons and both directions of change use common constants. -/
theorem nearby {ε : ℝ} (he : 0 < ε) (hu : ε < 1) (M : ℕ) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n m t s : ℕ,
      N ≤ n → m ≤ M*n → ε*n ≤ (t:ℝ) → t < s → (s:ℝ) ≤ (1-ε)*n → (s:ℝ) ≤ t+δ*n →
      (3*(s:ℝ)+2*ε*n ≤ 2*(m:ℝ) → (common m n t:ℝ)+(n:ℝ)^m*c ≤ count m n s) ∧
      (2*(t:ℝ)+ε*n ≤ m →
        (count m n t:ℝ)+(n:ℝ)^m*c ≤ possible m n s ∧
        ∀ v u : ℕ, (v=t ∧ u=s ∨ v=s ∧ u=t) →
          (n:ℝ)^m * ((s-t:ℕ):ℝ) * c ≤ (gap m n v u:ℝ)*n ∧
          (gap m n v u:ℝ)*n ≤ (n:ℝ)^m * ((s-t:ℕ):ℝ) * C) := by
  obtain ⟨d,b,hd,hb,N,near⟩ := Near.obstruction he hu M
  obtain ⟨a,C,e,ha,hC,he',P,scale⟩ := Sharp.scale he hu M
  refine ⟨min d e,min a b,C,lt_min hd he',lt_min ha hb,hC,N+P,?_⟩
  intro n m t s hn hm ht ts hs st
  have lo := mul_le_mul_of_nonneg_right (min_le_left d e) (Nat.cast_nonneg (α:=ℝ) n)
  have hi := mul_le_mul_of_nonneg_right (min_le_right d e) (Nat.cast_nonneg (α:=ℝ) n)
  obtain ⟨h₁,h₂⟩ := near n m t s (by omega) hm ht ts.le (by linarith) (by linarith)
  have small := mul_le_mul_of_nonneg_left (min_le_right a b) (by positivity : 0 ≤ (n:ℝ)^m)
  refine ⟨fun h => (add_le_add_right small _).trans (h₁ h),?_⟩
  intro len
  refine ⟨(add_le_add_right small _).trans (h₂ len),?_⟩
  obtain ⟨all,up⟩ := scale n m t s (by omega) hm ht ts hs (by linarith) len
  intro v u hv
  obtain ⟨lower,incl⟩ := all v u hv
  exact ⟨(mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans lower,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr incl) (Nat.cast_nonneg n)).trans up⟩

end MainResults
