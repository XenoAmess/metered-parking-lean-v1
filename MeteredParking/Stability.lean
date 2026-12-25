module

public import MeteredParking.Locality
public import MeteredParking.Windows
public import MeteredParking.Small
public import MeteredParking.Separated

@[expose] public section

namespace Stability
open Finset WordModel Shield Metered Locality
open scoped Classical

variable {m n t s : ℕ} {α ε : ℝ}

/-- Uniform continuity in probability of the entire success indicator,
under the coupling by the same preference word. -/
theorem stable (ha : 0 < α) (hu : α < 1) (M : ℕ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n m t s : ℕ, n₀ ≤ n → m ≤ M*n →
      (s:ℝ) ≤ α*n → (s:ℝ) ≤ t+δ*n →
      ((changes m n t s).card:ℝ) ≤ (n:ℝ)^m * ε := by
  obtain ⟨K,B,hk,hb,hd⟩ := parameter_choice ha hu
  obtain ⟨J,W,δ,hδ,near,far,pair⟩ := Small.choose K B M (by positivity : 0 < ε/3)
  refine ⟨δ,hδ,2*(K+3)*(B+K+3)+J*W,?_⟩
  intro n m t s hn hm hs hg
  obtain ⟨h,p⟩ := setup hk hb hd (by omega : 2*(K+3)*(B+K+3) ≤ n) hs
  have le := Locality.subset (m:=m) (t:=t) (n:=n) (J:=J) (W:=W) p.block p.span
  have ng := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card le).trans (card_union_le _ _))
  rw [Nat.cast_add] at ng
  unfold Locality.closed at ng
  have hw := Windows.bound p hm (by omega : J*W ≤ n)
  refine ng.trans ((add_le_add hw (pair m n t s (by have := p.room; omega) hm hg)).trans ?_)
  have hp : 0 ≤ (n:ℝ)^m := by positivity
  linarith only [mul_le_mul_of_nonneg_left near hp, mul_le_mul_of_nonneg_left far hp]

private theorem cover {P Q : (Fin m → Fin n) → Prop}
    (le : ∀ a, P a → Q a ∨ a ∈ changes m n t s) :
    Nat.card {a // P a} ≤ Nat.card {a // Q a} + (changes m n t s).card := by
  let f : {a // P a} → {a // Q a} ⊕ ↥(changes m n t s) := fun a =>
    if h : Q a.val then .inl ⟨a.val,h⟩ else .inr ⟨a.val,(le a.val a.property).resolve_left h⟩
  have hi : Function.Injective f := by
    let g : {a // Q a} ⊕ ↥(changes m n t s) → Fin m → Fin n :=
      Sum.elim Subtype.val Subtype.val
    have he (a) : g (f a) = a.val := by unfold f; split <;> rfl
    intro a b e
    exact Subtype.ext ((he a).symm.trans ((congrArg g e).trans (he b)))
  simpa only [Nat.card_sum,Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective f hi

theorem common_drop (le : t ≤ s) (m n : ℕ) :
    common m n t ≤ common m n s + (changes m n t s).card := by
  apply cover
  intro a ha
  by_cases good : Every s a
  · exact Or.inl good
  unfold Every at good
  push Not at good
  obtain ⟨u,hu,fail⟩ := good
  have ht : t ≤ u := le_of_not_gt fun h => fail (ha u h.le)
  exact Or.inr (mem_filter.mpr ⟨mem_univ _,t,u,le_rfl,le,ht,hu,ha t le_rfl,fail⟩)

theorem possible_drop (le : t ≤ s) (m n : ℕ) :
    possible m n t ≤ possible m n s + (changes m n t s).card := by
  apply cover
  rintro a ⟨r,hr,ok⟩
  by_cases good : SomeLong s a
  · exact Or.inl good
  have h : r ≤ s := le_of_not_gt fun h => good ⟨r,h.le,ok⟩
  exact Or.inr (mem_filter.mpr ⟨mem_univ _,r,s,hr,h,le,le_rfl,ok,fun f => good ⟨s,le_rfl,f⟩⟩)

end Stability
