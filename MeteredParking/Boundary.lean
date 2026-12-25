module

public import MeteredParking.Near
public import MeteredParking.Sharp
public import MeteredParking.Inclusion

@[expose] public section

namespace Metered

open Shield WordModel

/-- The two finite short-word containments that give the limiting thresholds. -/
theorem short_common {m n s t : ℕ} (ht : t < s) (hm : 2*m ≤ 3*s+5)
    {a : Fin m → Fin n} (h : SomeLong s a) : Every t a := by
  obtain ⟨r,hr,hw⟩ := h
  intro q hq
  exact Inclusion.short (by omega : q < r) (by omega) hw

theorem short_single {m n s t : ℕ} (ht : t < s) (hm : m ≤ s+t+2)
    {a : Fin m → Fin n} (h : SomeLong s a) : Success t a := by
  obtain ⟨r,hr,hw⟩ := h
  exact Inclusion.short (by omega : t < r) (by omega) hw

/-- At either critical length, even a small overshoot gives only a small
positive part of the reversed gap. No restriction on the gap s-t is needed. -/
theorem boundary {ε η : ℝ} (he : 0 < ε) (he' : ε < 1) (ha : 0 < η) (M : ℕ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∃ n₀ : ℕ, ∀ n m t s : ℕ, n₀ ≤ n → m ≤ M*n →
      t < s → (s:ℝ)+ε*n ≤ n →
      (2*(m:ℝ) ≤ 3*(s:ℝ)+2*ξ*n →
        (possible m n s:ℝ) ≤ (common m n t:ℝ) + (n:ℝ)^m*η) ∧
      ((m:ℝ) ≤ (s:ℝ)+t+ξ*n →
        (possible m n s:ℝ) ≤ (count m n t:ℝ) + (n:ℝ)^m*η) := by
  obtain ⟨δ,hd,n₀,st⟩ := Stability.stable (by linarith : 0 < 1-ε/2) (by linarith) M ha
  let ξ := min δ (ε/2)
  have hp : 0 < ξ := by unfold ξ; positivity
  refine ⟨ξ,hp,n₀,?_⟩
  intro n m t s hn hm ht hs
  have drop (r : ℕ) (lo : s ≤ r) (hi : (r:ℝ) ≤ (s:ℝ)+ξ*n) :
      (possible m n s:ℝ) ≤ (possible m n r:ℝ) + (n:ℝ)^m*η := by
    have h1 := mul_le_mul_of_nonneg_right (show ξ ≤ ε/2 from min_le_right _ _)
      (Nat.cast_nonneg (α:=ℝ) n)
    have h2 := mul_le_mul_of_nonneg_right (show ξ ≤ δ from min_le_left _ _)
      (Nat.cast_nonneg (α:=ℝ) n)
    have small := st n m s r hn hm (by linarith) (by linarith)
    have h := Nat.cast_le (α:=ℝ) |>.mpr (Stability.possible_drop lo m n)
    rw [Nat.cast_add] at h
    exact h.trans (add_le_add_right small _)
  have hz : 0 ≤ ξ*n := by positivity
  constructor
  · intro len
    let r := max s (m-s/2-1)
    have h1 : (r:ℝ) ≤ (s:ℝ)+ξ*n := by
      by_cases h : m-s/2-1 ≤ s
      · rw [show r = s from max_eq_left h]
        linarith
      have h2 : 2*(r:ℝ)+(s:ℝ) ≤ 2*(m:ℝ) := by
        exact_mod_cast (show 2*r+s ≤ 2*m by unfold r; omega)
      linarith
    have le : possible m n r ≤ common m n t :=
      include_count fun _ w => short_common (by unfold r; omega) (by unfold r; omega) w
    exact (drop r (le_max_left _ _) h1).trans (add_le_add_left (Nat.cast_le.mpr le) _)
  · intro len
    let r := max s (m-t)
    have h1 : (r:ℝ) ≤ (s:ℝ)+ξ*n := by
      by_cases h : m-t ≤ s
      · rw [show r = s from max_eq_left h]
        linarith
      have h2 : (r:ℝ)+t ≤ m := by exact_mod_cast (show r+t ≤ m by unfold r; omega)
      linarith
    have le : possible m n r ≤ count m n t :=
      include_count fun _ w => short_single (by unfold r; omega) (by unfold r; omega) w
    exact (drop r (le_max_left _ _) h1).trans (add_le_add_left (Nat.cast_le.mpr le) _)

end Metered
