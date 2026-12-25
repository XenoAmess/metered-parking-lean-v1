module

public import MeteredParking.WordModel
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace Capacity
open Finset

/-- In a time block of h arrivals the successful sites are all distinct.
Preferences among the last L sites must also park in those L sites. -/
theorem bound {m n r h H L : ℕ} {a : Fin m → Fin n}
    (good : WordModel.Success r a) (hh : 0 < h) (ht : h ≤ r) (hm : (m+h-1)/h ≤ H) :
    (univ.filter fun i => n ≤ (a i).val + L).card ≤ H * L := by
  obtain ⟨y,hy,distinct,_⟩ := good
  have room : m ≤ H*h := by
    have step := Nat.lt_div_mul_add (a := m+h-1) hh
    have le := Nat.mul_le_mul_right h hm
    omega
  have same (i j : Fin m) (he : i.val / h = j.val / h) : j.val ≤ i.val + r := by
    have lt := Nat.lt_div_mul_add (a := j.val) hh
    rw [← he] at lt
    have low := Nat.div_mul_le_self i.val h
    omega
  rw [show H * L = #(range H ×ˢ range L) by simp]
  apply card_le_card_of_injOn (fun i : Fin m => (i.val / h, n - 1 - y i))
  · intro i hi
    have ge := (mem_filter.mp hi).2
    obtain ⟨hl,hu⟩ := hy i
    refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hh).mpr ?_), mem_range.mpr ?_⟩
    · exact i.isLt.trans_le room
    · dsimp
      omega
  · intro i _ j _ he
    have hb : i.val / h = j.val / h := congrArg Prod.fst he
    have hz : n - 1 - y i = n - 1 - y j := congrArg Prod.snd he
    have eq : y i = y j := by
      have hi := (hy i).2
      have hj := (hy j).2
      omega
    rcases lt_trichotomy i.val j.val with lt | e | gt
    · exact False.elim (distinct i j lt (same i j hb) eq)
    · exact Fin.ext e
    · exact False.elim (distinct j i gt (same j i hb.symm) eq.symm)

end Capacity
