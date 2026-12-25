module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace BlockLower

variable {m n h k : ℕ}

/-- Concatenate the blocks. The index pair is the quotient and remainder by the block size. -/
private def join (hh : 0 < h) (E : Finset (Fin h → Fin n)) (v : Fin k → E)
    (i : Fin (k*h)) : Fin n :=
  (v ⟨i.val / h, (Nat.div_lt_iff_lt_mul hh).mpr i.isLt⟩).val
    ⟨i.val % h, Nat.mod_lt _ hh⟩

private theorem join_injective (hh : 0 < h) (E : Finset (Fin h → Fin n)) :
    Function.Injective (@join n h k hh E) := by
  intro v w e
  funext b
  apply Subtype.ext
  funext j
  have hi : j.val + b.val * h < k * h := by
    have hb := Nat.mul_le_mul_right h b.isLt
    rw [Nat.succ_mul] at hb
    omega
  have eq := congrFun e ⟨j.val + b.val * h, hi⟩
  simpa only [join, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt j.isLt,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt] using eq

/-- A complete sequence of admissible blocks determines an admissible prefix
and a free tail. Both are retained so that truncation causes no overcount. -/
theorem product_bound (hh : 0 < h) (E : Finset (Fin h → Fin n))
    (P : (Fin m → Fin n) → Prop)
    (good : ∀ a, (∀ b < (m+h-1)/h, ∃ w ∈ E,
      ∀ i : Fin m, i.val / h = b → w ⟨i.val % h, Nat.mod_lt _ hh⟩ = a i) → P a) :
    E.card ^ ((m+h-1)/h) ≤ Nat.card {a // P a} * n ^ (((m+h-1)/h)*h - m) := by
  let k := (m+h-1)/h
  have hlen : m ≤ k*h := by
    have H := Nat.lt_div_mul_add (a := m+h-1) hh
    unfold k
    omega
  let head (v : Fin k → E) (i : Fin m) := join hh E v ⟨i.val, lt_of_lt_of_le i.isLt hlen⟩
  have hhead (v : Fin k → E) : P (head v) := by
    apply good
    intro b hb
    refine ⟨(v ⟨b,hb⟩).val, (v ⟨b,hb⟩).property, ?_⟩
    intro i hi
    subst b
    rfl
  let tail (v : Fin k → E) (i : Fin (k*h - m)) := join hh E v ⟨m + i.val, by omega⟩
  let split : (Fin k → E) → {a // P a} × (Fin (k*h - m) → Fin n) :=
    fun v => (⟨head v, hhead v⟩, tail v)
  have inj : Function.Injective split := by
    intro u v he
    have ep : head u = head v := congrArg (fun x => x.1.val) he
    have et : tail u = tail v := congrArg Prod.snd he
    apply join_injective hh E
    funext j
    by_cases hj : j.val < m
    · exact congrFun ep ⟨j.val,hj⟩
    · have hx := congrFun et ⟨j.val-m, by omega⟩
      have heq : (⟨m + (j.val-m), by omega⟩ : Fin (k*h)) = j := Fin.ext (by dsimp; omega)
      change join hh E u ⟨m + (j.val-m), by omega⟩ =
        join hh E v ⟨m + (j.val-m), by omega⟩ at hx
      rwa [heq] at hx
  simpa only [k, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_finsetCard] using
    Nat.card_le_card_of_injective split inj

end BlockLower
