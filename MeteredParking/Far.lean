module

public import MeteredParking.Mass

@[expose] public section

namespace Far
open Finset Metered
open scoped Classical

variable {n h K b W : ℕ}

/-- Bad blocks with a violating interval starting at least W sites before cut b. -/
noncomputable def bad (n h K b W : ℕ) : Finset (Fin h → Fin n) :=
  univ.filter fun w => ∃ l x : ℕ, l < x ∧ x ≤ b ∧ W ≤ b-l ∧
    Flux.scale K * (x-l) + (b-x) < Flux.scale K * (K+2) * (Flux.demand w univ l x).card

private lemma single (hk : 0 < K) (hn : 0 < n) (hh : (K+3)*h ≤ n)
    (p : ℕ × ℕ) (hp : W ≤ p.1 + p.2) :
    ((invalid n b h K p).card : ℝ) ≤ (n:ℝ)^h * ratio K^W * (ratio K^p.1 * ratio K^p.2) := by
  have hr : 0 < ratio K := Real.exp_pos _
  let I := univ.filter fun i : Fin n => b-p.2-p.1 ≤ i.val ∧ i.val < b-p.2
  have hc : I.card ≤ p.1 := by
    have hi : I.card ≤ (Ico (b-p.2-p.1) (b-p.2)).card :=
      card_le_card_of_injOn Fin.val (fun _ e => mem_Ico.mpr (mem_filter.mp e).2)
        (fun _ _ _ _ e => Fin.ext e)
    rw [Nat.card_Ico] at hi
    omega
  have sub : invalid n b h K p ⊆
      univ.filter fun w : Fin h → Fin n => Flux.scale K*p.1+p.2 <
        Flux.scale K*(K+2)*(univ.filter fun i => w i ∈ I).card := by
    intro w hw
    obtain ⟨_,l,x,hl,hx,hL,hd,hbad⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have he : b-p.2 = x := by omega
    have hi : x-p.1 = l := by omega
    simpa only [I,mem_filter,mem_univ,true_and,Flux.demand,he,hi] using hbad
  refine le_trans (Nat.cast_le.mpr (card_le_card sub)) ?_
  refine le_trans (Tail.violation_bound (K+2) _ n h (by omega) (large_scale hk)
    hn hh _ _ I hc) ?_
  rw [mul_assoc ((n:ℝ)^h)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : Real.exp (-(Tail.gamma (K+2) (Flux.scale K)) * (p.1 + (p.2 : ℝ))) =
      ratio K^(p.1+p.2+(p.1+p.2)) := by
    unfold ratio
    rw [← Real.exp_natCast_mul]
    push_cast
    congr 1
    ring
  rw [he,← pow_add,← pow_add]
  exact pow_le_pow_of_le_one hr.le (ratio_lt K).le (Nat.add_le_add_right hp _)

/-- The estimate is uniform in the cut and in the street size. -/
theorem bound (hk : 0 < K) (hn : 0 < n) (hh : (K+3)*h ≤ n) (hb : b ≤ n) (W : ℕ) :
    ((bad n h K b W).card:ℝ) ≤ (n:ℝ)^h * Metered.ratio K ^ W / (1-Metered.ratio K)^2 := by
  let r := ratio K
  let P := (pairs n).filter fun p => W ≤ p.1+p.2
  have cover : bad n h K b W ⊆ P.biUnion (invalid n b h K) := by
    intro w hw
    obtain ⟨_,l,x,hl,hx,hw',hbad⟩ := mem_filter.mp hw
    refine mem_biUnion.mpr ⟨(x-l,b-x),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,?_⟩,mem_filter.mpr ⟨mem_univ _,l,x,hl,hx,rfl,rfl,hbad⟩⟩
    all_goals dsimp; omega
  have hr : 0 < r := Real.exp_pos _
  have hlt : r < 1 := ratio_lt K
  let S := ∑ i ∈ range (n+1), r^i
  have hs : 0 ≤ S := by unfold S; positivity
  have he : S * (1-r) ≤ 1 := by
    unfold S
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  have hp : S^2 * (1-r)^2 ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hs (by linarith)) he
  calc
    _ ≤ ∑ p ∈ P, ((invalid n b h K p).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le)
    _ ≤ ∑ p ∈ P, (n:ℝ)^h * r^W * (r^p.1 * r^p.2) :=
      sum_le_sum fun p hmem => single hk hn hh p (mem_filter.mp hmem).2
    _ ≤ ∑ p ∈ pairs n, (n:ℝ)^h * r^W * (r^p.1 * r^p.2) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (n:ℝ)^h * r^W * S^2 := by
      rw [← Finset.mul_sum,pairs,Finset.sum_product]
      simp only [← Finset.mul_sum, ← Finset.sum_mul,S,sq]
    _ ≤ (n:ℝ)^h * r^W / (1-r)^2 := by
      rw [le_div_iff₀ (pow_pos (sub_pos.mpr hlt) 2),mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hp

end Far
