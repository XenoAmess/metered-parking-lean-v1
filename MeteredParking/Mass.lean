module

public import MeteredParking.Tail
public import MeteredParking.Bridge
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset
open scoped Classical

namespace Metered

variable {m n N h K B : ℕ}

noncomputable def invalid (N n h K : ℕ) (p : ℕ × ℕ) : Finset (Fin h → Fin N) :=
  univ.filter fun a => ∃ l x : ℕ, l < x ∧ x ≤ n ∧ x-l = p.1 ∧ n-x = p.2 ∧
    Flux.scale K * p.1 + p.2 <
      Flux.scale K * (K+2) * (Flux.demand a univ l x).card

noncomputable def pairs (n : ℕ) := (range (n+1)) ×ˢ (range (n+1))

noncomputable def failures (N n h K : ℕ) :=
  (pairs n).biUnion (invalid N n h K)

def widen (hle : N ≤ n) (a : Fin h → Fin N) (i : Fin h) : Fin n :=
  ⟨(a i).val,lt_of_lt_of_le (a i).isLt hle⟩

theorem outside (hle : N ≤ n) (a : Fin h → Fin N) (ha : a ∉ failures N n h K) :
    Admissible (widen hle a) K := by
  intro l x hl hx
  by_contra! hlt
  apply ha
  apply mem_biUnion.mpr
  refine ⟨(x-l,n-x),mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,?_⟩
  · dsimp; omega
  · dsimp; omega
  · exact mem_filter.mpr ⟨mem_univ _,l,x,hl,hx,rfl,rfl,hlt⟩

lemma allowed (hle : N ≤ n) (half : 2 * (failures N n h K).card ≤ N^h) :
    ∃ E : Finset (Fin h → Fin n), (∀ w ∈ E, Admissible w K) ∧ N^h ≤ 2 * E.card := by
  let S := univ \ failures N n h K
  refine ⟨S.image (widen hle),?_,?_⟩
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    exact outside hle a (mem_sdiff.mp ha).2
  · have inj : Function.Injective (widen (h := h) hle) := by
      intro a b e
      exact funext fun i => Fin.ext (congrArg (fun z : Fin n => z.val) (congrFun e i))
    rw [card_image_of_injective _ inj]
    dsimp only [S]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin]
    omega

noncomputable def ratio (K : ℕ) := Real.exp (-Tail.gamma (K+2) (Flux.scale K) / 2)

lemma ratio_lt (K : ℕ) : ratio K < 1 := by
  apply Real.exp_lt_one_iff.mpr
  have hg : 0 < Tail.gamma (K+2) (Flux.scale K) := by
    unfold Tail.gamma Tail.rate Flux.scale
    positivity
  linarith

def Reserve (K B : ℕ) : Prop := 2 * ratio K ^ B ≤ (1 - ratio K)^2

theorem reserve_exists (K : ℕ) : ∃ B, Reserve K B := by
  have lt := ratio_lt K
  have hp : 0 < (1-ratio K)^2 / 2 := by
    have he : 0 < 1 - ratio K := by linarith
    positivity
  obtain ⟨B,hb⟩ := exists_pow_lt_of_lt_one hp lt
  exact ⟨B,by unfold Reserve; linarith⟩

lemma large_scale (hK : 0 < K) : 2*(K+2)+1 ≤ Flux.scale K := by
  have hp : 3 ≤ 3^K := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hK
  unfold Flux.scale
  nlinarith

lemma invalid_bound (hK : 0 < K) (hN : 0 < N) (hh : (K+2+1)*h ≤ N)
    (hB : N+B = n) (p : ℕ × ℕ) :
    ((invalid N n h K p).card : ℝ) ≤ (N : ℝ)^h * ratio K^B * (ratio K^p.1 * ratio K^p.2) := by
  have hr : 0 < ratio K := Real.exp_pos _
  by_cases hn : (invalid N n h K p).Nonempty
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨_,l,x,hl,hx,hL,hd,hbad⟩ := mem_filter.mp ha
    have hlN : l < N := by
      by_contra! hle
      have empty : Flux.demand a univ l x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun i hi => (not_lt.mpr (hle.trans (mem_filter.mp hi).2.1)) (a i).isLt
      rw [empty,card_empty,mul_zero] at hbad
      omega
    let I := univ.filter fun i : Fin N => l ≤ i.val ∧ i.val < x
    have hc : I.card ≤ p.1 := by
      rw [← hL, ← Nat.card_Ico]
      exact card_le_card_of_injOn Fin.val (fun i hi => mem_Ico.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ he => Fin.ext he)
    have sub : invalid N n h K p ⊆
        univ.filter fun w : Fin h → Fin N => Flux.scale K*p.1+p.2 <
          Flux.scale K*(K+2)*(univ.filter fun i => w i ∈ I).card := by
      intro w hw
      obtain ⟨_,l',x',hl',hx',hlx',hd',hbad'⟩ := mem_filter.mp hw
      have xe : x' = x := by omega
      have le : l' = l := by omega
      subst x' l'
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simpa only [I,mem_filter,mem_univ,true_and,Flux.demand] using hbad'
    refine le_trans (Nat.cast_le.mpr (card_le_card sub)) ?_
    refine le_trans (Tail.violation_bound (K+2) _ N h (by omega) (large_scale hK)
      hN hh _ _ I hc) ?_
    rw [mul_assoc ((N : ℝ)^h)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : Real.exp (-(Tail.gamma (K+2) (Flux.scale K)) * (p.1 + (p.2 : ℝ))) =
        ratio K^(p.1+p.2+(p.1+p.2)) := by
      unfold ratio
      rw [← Real.exp_natCast_mul]
      push_cast
      congr 1
      ring
    rw [he,← pow_add,← pow_add]
    apply pow_le_pow_of_le_one hr.le (ratio_lt K).le
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity

lemma geometric (r : ℝ) (hr : 0 < r) (lt : r < 1) (hb : 2*r^B ≤ (1-r)^2)
    (n : ℕ) (W : ℝ) (hw : 0 ≤ W) :
    2 * (∑ p ∈ pairs n, W * r^B * (r^p.1 * r^p.2)) ≤ W := by
  let S := ∑ i ∈ range (n+1), r^i
  have hs : 0 ≤ S := by unfold S; positivity
  have he : S * (1-r) ≤ 1 := by
    unfold S
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  have hp : (1-r)^2 * S^2 ≤ 1 := by
    rw [← mul_pow,mul_comm]
    exact pow_le_one₀ (mul_nonneg hs (by linarith)) he
  have hsum : ∑ p ∈ pairs n, W*r^B*(r^p.1*r^p.2) = W*r^B*S^2 := by
    rw [← Finset.mul_sum,pairs,Finset.sum_product]
    simp only [← Finset.mul_sum, ← Finset.sum_mul,S,sq]
  rw [hsum, show 2*(W*r^B*S^2) = W*((2*r^B)*S^2) by ring]
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hb (sq_nonneg S)).trans hp)
    hw).trans_eq (mul_one W)

theorem half (hK : 0 < K) (hN : 0 < N) (hh : (K+2+1)*h ≤ N)
    (hB : N+B = n) (reserve : Reserve K B) :
    2 * (failures N n h K).card ≤ N^h := by
  have ub : ((failures N n h K).card : ℝ) ≤
      ∑ p ∈ pairs n, ((invalid N n h K p).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  have hh' := ub.trans (Finset.sum_le_sum (fun p _ => invalid_bound hK hN hh hB p))
  have ht := (mul_le_mul_of_nonneg_left hh' (by norm_num : (0 : ℝ) ≤ 2)).trans
    (geometric (ratio K) (Real.exp_pos _) (ratio_lt K) reserve n ((N : ℝ)^h) (by positivity))
  exact_mod_cast ht

end Metered
