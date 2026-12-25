module

public import MeteredParking.Separated
public import MeteredParking.Short

@[expose] public section


namespace Metered
open WordModel

theorem lower {m n t h K B : ℕ} (p : Conditions n t h K B) (hm : 0 < m) :
    (n : ℝ)^m ≤ (Shield.total m n t : ℝ) * Real.exp (cost K B * (m : ℝ) / n) := by
  by_cases hlong : h ≤ m
  · exact long_lower p hlong
  obtain ⟨E,ok,sz⟩ := many p
  refine Short.short_bound hm (by omega : m ≤ h)
    (lt_of_le_of_lt (Nat.zero_le B) p.room) p.length E ?_ (Rates.cost_block p.room p.fits) sz
  intro w hw b hb
  rw [Nat.succ_mul] at hb
  apply subword p.pos (ok w hw) (fun i : Fin m => ⟨b*m+i.val,by omega⟩)
  intro i j he
  have h' : b*m+i.val = b*m+j.val := congrArg Fin.val he
  exact Fin.ext (by omega)

/-- Exponential lower estimate with no loss depending on the street size in C. -/
theorem safe_lower {α : ℝ} (hα : 0 < α) (ha : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n t m : ℕ, n₀ ≤ n → (t:ℝ) ≤ α*n → 0 < m →
    (n : ℝ)^m ≤ (Shield.total m n t : ℝ) * Real.exp (C * (m : ℝ) / n) := by
  obtain ⟨K,B,hk,hb,hd⟩ := parameter_choice hα ha
  refine ⟨cost K B,by unfold cost; positivity,2*(K+3)*(B+K+3),?_⟩
  intro n t m hn ht hm
  obtain ⟨h,p⟩ := setup hk hb hd hn ht
  exact lower p hm

theorem uniform_lower {α : ℝ} (hα : 0 < α) (ha : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n t m : ℕ, n₀ ≤ n → (t:ℝ) ≤ α*n → 0 < m →
    (n : ℝ)^m ≤ (count m n t : ℝ) * Real.exp (C * (m : ℝ) / n) := by
  obtain ⟨C,hc,n₀,h⟩ := safe_lower hα ha
  refine ⟨C,hc,n₀,?_⟩
  intro n t m hn ht hm
  refine (h n t m hn ht hm).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  exact Nat.cast_le.mpr ((Shield.safe_le _ _ _).trans (Shield.common_le _ _ _))

end Metered
