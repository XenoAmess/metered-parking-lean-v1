module

public import MeteredParking.Locality
public import MeteredParking.Preserve
public import MeteredParking.Capacity
public import MeteredParking.Swap

@[expose] public section

namespace Layers
open Finset Locality
open scoped Classical

variable {m n t s h K H k : ℕ}

/-- A change with the first relevant pair at depth between k² and (k+1)². -/
noncomputable def layer (m n t s k : ℕ) :=
  (changes m n t s ∩ Pairs.bad m n t s ((k+1)^2)) \ Pairs.bad m n t s (k*k)

theorem cover (hh : 0 < h) (hs : s+h ≤ K*h) :
    changes m n t s ⊆ (range n).biUnion (layer m n t s) := by
  intro a ha
  have hbad : a ∈ Pairs.bad m n t s (2*n) := by
    apply (mem_union.mp (Locality.subset (J:=2) (W:=n) hh hs ha)).resolve_left
    intro no
    apply (mem_filter.mp no).2 1 (by omega)
    simp only [one_mul, Nat.sub_self]
    intro b l x hl hx
    omega
  have hex : ∃ r : ℕ, a ∈ Pairs.bad m n t s ((r+1)^2) := by
    obtain ⟨i,j,h₁,h₂,_,_⟩ := (mem_filter.mp hbad).2
    have hn := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (n+1)
    exact ⟨n,mem_filter.mpr ⟨mem_univ _,i,j,h₁,h₂,by omega,by omega⟩⟩
  let r := Nat.find hex
  have hr : a ∈ Pairs.bad m n t s ((r+1)^2) := Nat.find_spec hex
  have low : a ∉ Pairs.bad m n t s (r*r) := by
    intro h
    cases h' : r with
    | zero =>
      rw [h'] at h
      obtain ⟨i,j,_,_,hx,_⟩ := (mem_filter.mp h).2
      omega
    | succ v =>
      rw [h',← sq] at h
      have : r ≤ v := Nat.find_min' hex h
      omega
  have hn : r*r < n := by
    by_contra! ge
    obtain ⟨i,j,h₁,h₂,_,_⟩ := (mem_filter.mp hr).2
    exact low (mem_filter.mpr ⟨mem_univ _,i,j,h₁,h₂,by omega,by omega⟩)
  have rlt := (Nat.le_mul_self r).trans_lt hn
  exact mem_biUnion.mpr ⟨r,mem_range.mpr rlt,
    mem_sdiff.mpr ⟨mem_inter.mpr ⟨ha,hr⟩,low⟩⟩

theorem estimate (hh : 0 < h) (hs : s+h ≤ K*h) (ht : h ≤ t) (hm : (m+h-1)/h ≤ H) :
    (layer m n t s k).card * h ≤ (closed m n h K k k).card * (H*(k+1)^2)^2 * (s-t) := by
  apply Swap.bound (L:=(k+1)^2)
  intro a ha
  obtain ⟨both,none⟩ := mem_sdiff.mp ha
  obtain ⟨change,hit⟩ := mem_inter.mp both
  have shut := (mem_union.mp (Locality.subset hh hs change)).resolve_right none
  obtain ⟨r,_,htr,_,_,_,ok,_⟩ := (mem_filter.mp change).2
  have sz := Capacity.bound (L:=(k+1)^2) ok hh (ht.trans htr) hm
  obtain ⟨i,j,lo,hi,ip,jp⟩ := (mem_filter.mp hit).2
  let f : Fin h → Fin m := fun u => ⟨i.val/h*h+u.val, by
    have := Nat.div_mul_le_self i.val h
    omega⟩
  refine ⟨i,j,lo,hi,f,fun x y e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)),?_⟩
  intro u
  have he : i.val/h = (f u).val/h := by
    dsimp [f]
    rw [Nat.mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt u.isLt, add_zero]
  have ne : j ≠ f u := by
    have := Nat.div_mul_le_self i.val h
    intro neq
    have heq : j.val = i.val/h*h+u.val := congrArg Fin.val neq
    omega
  refine ⟨mem_filter.mpr ⟨mem_univ _,fun b hb hc =>
    (mem_filter.mp shut).2 b hb ((Preserve.clear a i (f u) he).mp hc)⟩,?_,?_,?_⟩
  · unfold Swap.high
    rwa [Preserve.high]
  · exact mem_filter.mpr ⟨mem_univ _,by simpa only [Function.comp_apply,Equiv.swap_apply_right]⟩
  · have ne' : j ≠ i := by omega
    exact mem_filter.mpr ⟨mem_univ _,by
      simpa only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ne' ne]⟩

end Layers
