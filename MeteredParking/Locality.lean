module

public import MeteredParking.Barrier
public import MeteredParking.Pairs

@[expose] public section

namespace Locality
open Finset WordModel
open scoped Classical

noncomputable def changes (m n t s : ℕ) : Finset (Fin m → Fin n) :=
  univ.filter fun a => ∃ r u : ℕ, t ≤ r ∧ r ≤ s ∧ t ≤ u ∧ u ≤ s ∧
    Success r a ∧ ¬ Success u a

noncomputable def closed (m n h K W J : ℕ) : Finset (Fin m → Fin n) :=
  univ.filter fun a => ∀ j < J, ¬ Barrier.Clear a h K (n-j*W)

/-- One clear cut and no change of overlap above it make the success
indicator constant over the whole interval of meters. -/
theorem subset {m n h K W J t s : ℕ} (hh : 0 < h) (span : s+h ≤ K*h) :
    changes m n t s ⊆ closed m n h K W J ∪ Pairs.bad m n t s (J*W) := by
  intro a ha
  obtain ⟨r,u,htr,hrs,htu,hus,hr,hu⟩ := (mem_filter.mp ha).2
  apply mem_union.mpr
  by_cases bad : a ∈ Pairs.bad m n t s (J*W)
  · exact Or.inr bad
  refine Or.inl (mem_filter.mpr ⟨mem_univ _,?_⟩)
  intro j hj clear
  have width := Nat.mul_le_mul_right W hj.le
  have agree (v : ℕ) (lo : t ≤ v) (hi : v ≤ s) : Success v a ↔ Success s a := by
    refine Barrier.same hh span hi (Nat.sub_le _ _) clear ?_
    intro p q hp hq ap aq
    exact bad (mem_filter.mpr ⟨mem_univ _,p,q,by omega,hq,by omega,by omega⟩)
  exact hu ((agree u htu hus).mpr ((agree r htr hrs).mp hr))

end Locality
