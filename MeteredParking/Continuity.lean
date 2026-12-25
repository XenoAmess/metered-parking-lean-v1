module

public import MeteredParking.Lipschitz

@[expose] public section

namespace Continuity
open Finset Locality Metered Layers

variable {m n h K B M s t W J : ℕ}

/-- Equation (17), for any number of bands and any width fitting in the street. -/
theorem finite (p : Conditions n s h K B) (hm : m ≤ M*n) (hw : J*W ≤ n) (t : ℕ) :
    ((changes m n t s).card:ℝ) / (n:ℝ)^m ≤
      Screen.loss K B M ^ J + (J:ℝ) * (↑(8*(K+3)*M : ℕ) : ℝ) * ratio K ^ W /
        (1-ratio K)^2 + (m:ℝ) * ((s-t:ℕ):ℝ) * (((J:ℝ)*W)/n)^2 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) p.room)
  have pair : ((Pairs.bad m n t s (J*W)).card:ℝ) ≤
      (n:ℝ)^m * m * ((s-t:ℕ):ℝ) * (((J:ℝ)*W)/n)^2 := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hn _)]
    exact_mod_cast Pairs.bound m n t s (J*W)
  have le := Locality.subset (m:=m) (t:=t) (n:=n) (J:=J) (W:=W) p.block p.span
  have ub := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card le).trans (card_union_le _ _))
  rw [Nat.cast_add] at ub
  unfold Locality.closed at ub
  rw [div_le_iff₀ (pow_pos hn _)]
  refine (ub.trans (add_le_add (Windows.bound p hm hw) pair)).trans_eq ?_
  change _ + (n:ℝ)^m * ((J:ℝ) * (↑(8*(K+3)*M : ℕ) : ℝ) *
    (ratio K ^ W / (1-ratio K)^2)) + _ = _
  ring

noncomputable def term (K B M k : ℕ) : ℝ :=
  (Screen.loss K B M ^ k + (k:ℝ)*((↑(8*(K+3)*M : ℕ) : ℝ)/(1-ratio K)^2) *
    ratio K ^ k)*((k:ℝ)+1)^4

noncomputable def constant (K B M : ℕ) : ℝ :=
  (↑(4*(K+3) : ℕ) : ℝ) * (↑(8*(K+3)*M : ℕ) : ℝ)^2 * ∑' k, term K B M k

private lemma nonneg (K B M k : ℕ) : 0 ≤ term K B M k := by
  have hx := Screen.nonneg K B M
  have hy : 0 < ratio K := Real.exp_pos _
  unfold term
  positivity

theorem summable (K B M : ℕ) : Summable (term K B M) := by
  obtain ⟨X,_,bound⟩ := Series.bound (Screen.nonneg K B M) (Screen.below K B M)
    (Real.exp_nonneg _) (ratio_lt K)
    (show 0 ≤ (↑(8*(K+3)*M : ℕ) : ℝ)/(1-ratio K)^2 by positivity)
  exact summable_of_sum_range_le (nonneg K B M) bound

/-- The explicit series constant in the interior estimate of Theorem 8. -/
theorem linear (p : Conditions n s h K B) (hm : m ≤ M*n) (ht : h ≤ t) :
    ((changes m n t s).card:ℝ) / (n:ℝ)^m ≤
      constant K B M * (((s-t:ℕ):ℝ) / n) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) p.room)
  have total : (changes m n t s).card ≤ ∑ k ∈ range n, (layer m n t s k).card :=
    (card_le_card (cover p.block p.span)).trans card_biUnion_le
  have e := sum_le_sum (s:=range n) (fun k _ => Lipschitz.layer_bound p hm ht k)
  rw [← sum_mul,← mul_sum] at e
  have series := (summable K B M).sum_le_tsum (range n) (fun k _ => nonneg K B M k)
  have all : ((changes m n t s).card:ℝ)*h ≤
      (n:ℝ)^m * (↑(8*(K+3)*M : ℕ) : ℝ)^2 * ((s-t:ℕ):ℝ) * ∑' k, term K B M k := by
    refine le_trans ?_ (e.trans (mul_le_mul_of_nonneg_left series (by positivity)))
    exact_mod_cast Nat.mul_le_mul_right h total
  rw [← mul_div_assoc,div_le_div_iff₀ (pow_pos hn _) hn]
  calc
    _ ≤ ((changes m n t s).card:ℝ)*(↑(4*(K+3)*h:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr p.length) (by positivity)
    _ = ((changes m n t s).card:ℝ)*h*(↑(4*(K+3):ℕ):ℝ) := by rw [Nat.cast_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right all (Nat.cast_nonneg (α:=ℝ) (4*(K+3)))
    _ = _ := by unfold constant; ring

end Continuity
