module

public import MeteredParking.Barrier

@[expose] public section

namespace Preserve
open Finset

/-- Permuting two arrivals within a time block preserves every demand at that cut. -/
theorem clear {m n h K b : ℕ} (a : Fin m → Fin n) (i k : Fin m) (he : i.val/h = k.val/h) :
    Barrier.Clear (a ∘ Equiv.swap i k) h K b ↔ Barrier.Clear a h K b := by
  have same (u : Fin m) : (Equiv.swap i k u).val/h = u.val/h := by
    by_cases hi : u = i
    · subst u
      rw [Equiv.swap_apply_left,he]
    by_cases hk : u = k
    · subst u
      rw [Equiv.swap_apply_right,he]
    rw [Equiv.swap_apply_of_ne_of_ne hi hk]
  have eq (j l x : ℕ) :
      (Flux.demand (a ∘ Equiv.swap i k) (Flux.bucket (fun u => u.val/h) j) l x).card =
      (Flux.demand a (Flux.bucket (fun u => u.val/h) j) l x).card := by
    apply card_equiv (Equiv.swap i k)
    intro u
    simp only [Flux.demand, Flux.bucket, mem_filter, mem_univ, Function.comp_apply, same]
  unfold Barrier.Clear
  simp_rw [eq]

theorem high {m n : ℕ} (a : Fin m → Fin n) (i k : Fin m) (L : ℕ) :
    (Finset.univ.filter fun j => n ≤ ((a ∘ Equiv.swap i k) j).val + L).card =
    (Finset.univ.filter fun j => n ≤ (a j).val + L).card := by
  apply card_equiv (Equiv.swap i k)
  intro j
  simp only [mem_filter, mem_univ, Function.comp_apply]

end Preserve
