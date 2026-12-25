module

public import MeteredParking.Near
public import MeteredParking.Sharp

@[expose] public section

namespace Examples
open Markers WordModel Shield

/-- The two directed differences have opposite signs in the original comparison. -/
theorem balance (m n t s : ℕ) :
    (count m n t:ℝ) - count m n s = (gap m n s t:ℝ) - gap m n t s := by
  classical
  have split (u v : ℕ) : count m n u =
      Nat.card {a : Fin m → Fin n // Success u a ∧ Success v a} + gap m n v u := by
    unfold count gap
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype,
      ← Finset.filter_filter, ← Finset.filter_filter, Finset.card_filter_add_card_filter_not]
  have h := split s t
  simp_rw [@and_comm (Success s _) (Success t _)] at h
  rw [split t s,h,Nat.cast_add,Nat.cast_add]
  ring

/-- Adjacent meters throughout a compact subinterval of the interior.
Each directed difference is multiplied by n to use the same normalization. -/
theorem adjacent {ε : ℝ} (he : 0 < ε) (he' : ε < 1) (M : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n m t : ℕ, n₀ ≤ n → m ≤ M*n →
      ε*n ≤ (t:ℝ) → (t:ℝ) ≤ (1-ε)*n → 2*(t:ℝ)+ε*n ≤ m →
      ((n:ℝ)^m*c ≤ (count m n (t+1):ℝ) - common m n t ∧
        (count m n (t+1):ℝ) - common m n t ≤ (n:ℝ)^m) ∧
      ((n:ℝ)^m*c ≤ (possible m n (t+1):ℝ) - count m n t ∧
        (possible m n (t+1):ℝ) - count m n t ≤ (n:ℝ)^m) ∧
      ∀ v u : ℕ, (v=t ∧ u=t+1 ∨ v=t+1 ∧ u=t) →
        (n:ℝ)^m*c ≤ (gap m n v u:ℝ)*n ∧ (gap m n v u:ℝ)*n ≤ (n:ℝ)^m*C := by
  have ha : 0 < ε/2 := by positivity
  have hb : ε/2 < 1 := by linarith
  obtain ⟨δ,a,hδ,ha',N,large⟩ := Near.obstruction ha hb M
  obtain ⟨b,C,θ,hb',hC,hθ,L,sharp⟩ := Sharp.scale ha hb M
  let r := min (ε/2) (min δ θ)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (3/r)
  refine ⟨min a b,C,by positivity,hC,N+L+K,?_⟩
  intro n m t hn hm ht ht' len
  have amp (x : ℝ) (hx : r ≤ x) : 3 ≤ x*n := calc
    3 ≤ (K:ℝ)*r := ((div_lt_iff₀ hr).mp hK).le
    _ ≤ (n:ℝ)*x := mul_le_mul (by exact_mod_cast (show K ≤ n by omega)) hx hr.le
      (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _
  have ae := amp _ (min_le_left _ _)
  have hlow : ε/2*n ≤ (t:ℝ) := by linarith
  have hhigh : (↑(t+1:ℕ):ℝ) + ε/2*n ≤ n := by push_cast; linarith
  have close (x : ℝ) (hx : r ≤ x) : (↑(t+1:ℕ):ℝ) ≤ t+x*n := by
    push_cast
    linarith only [amp x hx]
  obtain ⟨h₁,h₂⟩ := large n m t (t+1) (by omega) hm hlow (by omega) hhigh
    (close δ ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨low,high⟩ := sharp n m t (t+1) (by omega) hm hlow (by omega)
    (by linarith) (close θ ((min_le_right _ _).trans (min_le_right _ _))) (by linarith)
  have hp : (n:ℝ)^m * min a b ≤ (n:ℝ)^m*a :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have hu : (possible m n (t+1):ℝ) ≤ (n:ℝ)^m := by exact_mod_cast possible_bound m n (t+1)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact le_sub_iff_add_le'.mpr ((add_le_add_right hp _).trans (h₁ (by push_cast; linarith)))
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans ((Nat.cast_le.mpr
      (le_possible m n (t+1))).trans hu)
  · exact le_sub_iff_add_le'.mpr ((add_le_add_right hp _).trans (h₂ (by linarith)))
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans hu
  · intro v u dir
    obtain ⟨lo,incl⟩ := low v u dir
    rw [Nat.add_sub_cancel_left, Nat.cast_one, mul_one] at lo high
    exact ⟨(mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans lo,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr incl) (Nat.cast_nonneg _)).trans high⟩

/-- The introductory example, with exactly twice as many cars as sites. -/
theorem twice {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n t : ℕ, n₀ ≤ n →
      ε*n ≤ (t:ℝ) → (t:ℝ) ≤ (1-ε)*n →
      ((n:ℝ)^(2*n)*c ≤ (count (2*n) n (t+1):ℝ) - common (2*n) n t ∧
        (count (2*n) n (t+1):ℝ) - common (2*n) n t ≤ (n:ℝ)^(2*n)) ∧
      ((n:ℝ)^(2*n)*c ≤ (possible (2*n) n (t+1):ℝ) - count (2*n) n t ∧
        (possible (2*n) n (t+1):ℝ) - count (2*n) n t ≤ (n:ℝ)^(2*n)) ∧
      ∀ v u : ℕ, (v=t ∧ u=t+1 ∨ v=t+1 ∧ u=t) →
        (n:ℝ)^(2*n)*c ≤ (gap (2*n) n v u:ℝ)*n ∧
        (gap (2*n) n v u:ℝ)*n ≤ (n:ℝ)^(2*n)*C := by
  obtain ⟨c,C,hc,hC,N,h⟩ := adjacent he he' 2
  refine ⟨c,C,hc,hC,N,?_⟩
  intro n t hn ht ht'
  apply h n (2*n) t hn le_rfl ht ht'
  push_cast
  linarith [show 0 ≤ ε*(n:ℝ) by positivity]

end Examples
