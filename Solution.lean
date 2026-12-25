module

public import MeteredParking

@[expose] public section

namespace Markers
open WordModel Shield
variable {m N q s d t : ℕ}
theorem verified_table (a b c e : Fin m) (w : Fin m → Fin N) (hw : Safe s w)
    (hab : a.val+q < b.val) (hbc : b.val < c.val) (hce : c.val < e.val)
    (hab' : b.val ≤ a.val+s) (hbc' : c.val ≤ b.val+q) (hce' : e.val ≤ c.val+q)
    (hac : a.val+s < c.val) (hbe : b.val+s < e.val) :
    let v : Fin m → Fin (N+2) := fun i =>
      if i = e then ⟨N+1,Nat.lt_succ_self _⟩ else
      if i = a ∨ i = b ∨ i = c ∨ i = e then ⟨N,Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩ else ⟨(w i).val,Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (w i).isLt)⟩
    (∀ y, Trace s v y →
      y a = N ∧ y b = N+1 ∧ y c = N ∧ y e = N+1 ∧ (∀ i, y i < N+2)) ∧
    (∀ y, Trace q v y →
      y a = N ∧ y b = N ∧ y c = N+1 ∧ y e = N+2 ∧ (∀ i, i < e → y i < N+2)) := table a b c e w hw hab hbc hce hab' hbc' hce' hac hbe
end Markers

namespace Markers
open WordModel Shield
variable {m N q s d t : ℕ}
theorem verified_table_rev (a b c e : Fin m) (w : Fin m → Fin N) (hw : Safe s w)
    (hab : a.val+q < b.val) (hbc : b.val < c.val) (hce : c.val < e.val)
    (hab' : b.val ≤ a.val+s) (hbc' : c.val ≤ b.val+q) (hce' : e.val ≤ c.val+q)
    (hac : a.val+s < c.val) (hbe : b.val+s < e.val) :
    let v : Fin m → Fin (N+2) := fun i =>
      if i = c then ⟨N,Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩ else
      if i = a ∨ i = b ∨ i = c ∨ i = e then ⟨N+1,Nat.lt_succ_self _⟩ else ⟨(w i).val,Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (w i).isLt)⟩
    (∀ y, Trace q v y →
      y a = N+1 ∧ y b = N+1 ∧ y c = N ∧ y e = N+1 ∧ (∀ i, y i < N+2)) ∧
    (∀ y, Trace s v y →
      y a = N+1 ∧ y b = N+2 ∧ (∀ i, i < b → y i < N+2)) := table_rev a b c e w hw hab hbc hce hab' hbc' hce' hac hbe
end Markers

namespace Short
open Shield
variable {m n t h u B : ℕ}
theorem verified_segment_bound (hm : 0 < m) (E : Finset (Fin h → Fin n))
    (ok : ∀ w ∈ E, ∀ b : ℕ, ∀ hb : (b+1)*m ≤ h, Safe t
      (fun i : Fin m => w ⟨b*m+i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (b*m)) ((Nat.succ_mul b m) ▸ hb)⟩)) :
    E.card ≤ (total m n t)^(h/m) * n^(h%m) := segment_bound hm E ok
end Short

namespace Short
open Shield
variable {m n t h u B : ℕ}
theorem verified_short_bound (hm : 0 < m) (hmh : m ≤ h) (hn : 0 < n)
    (hnuh : n ≤ 4*(u+1)*h) (E : Finset (Fin h → Fin n))
    (ok : ∀ w ∈ E, ∀ b : ℕ, ∀ hb : (b+1)*m ≤ h, Safe t
      (fun i : Fin m => w ⟨b*m+i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (b*m)) ((Nat.succ_mul b m) ▸ hb)⟩))
    (h1 : (n : ℝ)^h * 2 ≤ ((n-B : ℕ):ℝ)^h * Real.exp ((B:ℝ)+1))
    (h2 : (n-B)^h ≤ 2*E.card) :
    (n:ℝ)^m ≤ (total m n t : ℝ) * Real.exp (8*((u:ℝ)+1)*((B:ℝ)+1)*(m:ℝ)/n) := short_bound hm hmh hn hnuh E ok h1 h2
end Short
