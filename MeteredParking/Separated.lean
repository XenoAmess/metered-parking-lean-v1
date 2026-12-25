module

public import MeteredParking.Claims
public import MeteredParking.Density

@[expose] public section

namespace Metered

open WordModel
variable {K B n t s m : ℕ} {α β : ℝ}

theorem parameter_choice (hα : 0 < α) (ha : α < 1) :
    ∃ K B : ℕ, 0 < K ∧ Reserve K B ∧ 5 < ((K+3 : ℕ) : ℝ)*(1-α) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (5/(1-α))
  have H : 5 < (K:ℝ)*(1-α) := (div_lt_iff₀ (by linarith)).mp hK
  obtain ⟨B,hb⟩ := reserve_exists K
  have hp : 0 < K := by
    have hc : (K:ℝ)*(1-α) ≤ (K:ℝ)*1 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hα.le) (by positivity)
    exact_mod_cast (show 0 < (K:ℝ) by linarith)
  refine ⟨K,B,hp,hb,?_⟩
  push_cast
  linarith

theorem setup (hk : 0 < K) (hb : Reserve K B) (ha : 5 < ((K+3 : ℕ) : ℝ)*(1-α))
    (hn : 2*(K+3)*(B+K+3) ≤ n) (ht : (t:ℝ) ≤ α*n) :
    ∃ h, Conditions n t h K B := by
  obtain ⟨h,a,b,c,d,e⟩ := Density.choose_size ha hn ht
  exact ⟨h,hk,a,hb,b,c,d,e⟩

open Shield

theorem simultaneous {L : ℝ} (hα : 0 < α) (ha : α < 1) (hl : 0 < L) :
    ∃ β : ℝ, α < β ∧ β < 1 ∧ ∃ n₀ : ℕ, ∀ n t s m : ℕ, n₀ ≤ n →
      (t:ℝ) ≤ α*n → β*n ≤ (s:ℝ) →
      possible m n s ≤ common m n t ∧ (possible m n s < common m n t ↔ t+2 ≤ m) ∧
      (s+1 < m → (possible m n s:ℝ) * Real.exp L ^ (m/(s+1)) < (common m n t:ℝ)) := by
  obtain ⟨K,B,hk,hb,hd⟩ := parameter_choice hα ha
  obtain ⟨β,haβ,hβ,hg⟩ :=
    Density.choose_threshold ha (Real.exp (1+(cost K B+L))) (Real.exp_pos _)
  refine ⟨β,haβ,hβ,2*(K+3)*(B+K+3),?_⟩
  intro n t s m hn ht hs
  obtain ⟨h,p⟩ := setup hk hb hd hn ht
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le B) p.room)
  have hts : t < s := by
    exact_mod_cast (ht.trans_lt ((mul_lt_mul_of_pos_right haβ hp).trans_le hs))
  have htn : t < n := by
    exact_mod_cast (ht.trans_lt ((mul_lt_mul_of_pos_right ha hp).trans_eq (one_mul _)))
  by_cases hm : m ≤ s+1
  · exact ⟨(initial hm htn hts).1,(initial hm htn hts).2,fun g => False.elim (by omega)⟩
  have ratio : (possible m n s:ℝ) * Real.exp L ^ (m/(s+1)) < (common m n t:ℝ) := by
    by_cases hsn : s < n
    · have strict := Rates.compare_counts (L:=L) (by omega : s+1 ≤ m)
        hsn p.block p.room p.fits p.length (padded p m) (Shield.upper m n s) (hg n s hs hsn)
      exact strict.trans_le (Nat.cast_le.mpr (safe_le _ _ _))
    · have lt := full (by omega : n ≤ s) htn (by omega : s+1 < m)
      have hz : possible m n s = 0 := by
        have hzero : IsEmpty {a : Fin m → Fin n // SomeLong s a} := by
          refine ⟨?_⟩
          rintro ⟨a,r,hr,hw⟩
          exact impossible (by omega) (by omega) hw
        exact Nat.card_of_isEmpty
      rw [hz,Nat.cast_zero,zero_mul]
      exact Nat.cast_pos.mpr (by omega)
  have strict : possible m n s < common m n t := by
    have h1 : 1 ≤ Real.exp L := Real.one_le_exp hl.le
    exact Nat.cast_lt (α:=ℝ) |>.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_pow₀ h1)).trans_lt ratio)
  exact ⟨strict.le,⟨fun _ => by omega,fun _ => strict⟩,fun _ => ratio⟩

/-- The original single-meter comparison follows by taking a single member on each side. -/
theorem separated (hα : 0 < α) (ha : α < 1) :
    ∃ β : ℝ, α < β ∧ β < 1 ∧ ∃ n₀ : ℕ, ∀ n t s m : ℕ, n₀ ≤ n →
      (t:ℝ) ≤ α*n → β*n ≤ (s:ℝ) →
      count m n s ≤ count m n t ∧ (count m n s < count m n t ↔ t+2 ≤ m) := by
  obtain ⟨β,h1,h2,n₀,h⟩ := simultaneous hα ha (by norm_num : (0:ℝ)<1)
  refine ⟨β,h1,h2,n₀,?_⟩
  intro n t s m hn ht hs
  obtain ⟨le,iff,_⟩ := h n t s m hn ht hs
  refine ⟨(le_possible _ _ _).trans (le.trans (common_le _ _ _)),?_,?_⟩
  · intro lt
    by_contra! hm
    have hp : t ≤ s := by
      exact_mod_cast ht.trans ((mul_le_mul_of_nonneg_right h1.le (Nat.cast_nonneg n)).trans hs)
    exact lt.ne (count_initial (by omega) (by omega))
  · intro hm
    exact (le_possible _ _ _).trans_lt ((iff.mpr hm).trans_le (common_le _ _ _))

end Metered
