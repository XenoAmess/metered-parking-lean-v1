module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Series
open Finset

private theorem fourth {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) (a : ℕ) :
    Summable (fun k : ℕ => (k:ℝ)^a * r^k * ((k:ℝ)+1)^4) := by
  have h (b : ℕ) := summable_pow_mul_geometric_of_norm_lt_one (a+b)
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr])
  refine (((((h 0).add ((h 1).mul_left 4)).add ((h 2).mul_left 6)).add
    ((h 3).mul_left 4)).add (h 4)).congr ?_
  intro k
  simp only [pow_add]
  ring

/-- Uniform partial-sum bound for the two geometric tails weighted by the
fourth power of the distance from the end of the street. -/
theorem bound {x y z : ℝ} (hx : 0 ≤ x) (h1 : x < 1) (hy : 0 ≤ y)
    (h2 : y < 1) (hz : 0 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (∑ k ∈ range N, (x^k + (k:ℝ)*z*y^k)*((k:ℝ)+1)^4) ≤ C := by
  let f := fun k : ℕ => (x^k + (k:ℝ)*z*y^k)*((k:ℝ)+1)^4
  have hs : Summable f := by
    refine ((fourth hx h1 0).add ((fourth hy h2 1).mul_left z)).congr ?_
    intro k
    unfold f
    ring
  have hp (k : ℕ) : 0 ≤ f k := by unfold f; positivity
  refine ⟨(∑' k, f k) + 1, add_pos_of_nonneg_of_pos (tsum_nonneg hp) zero_lt_one, ?_⟩
  intro N
  exact (hs.sum_le_tsum (range N) (fun k _ => hp k)).trans
    (le_add_of_nonneg_right zero_le_one)

end Series
