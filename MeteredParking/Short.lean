module

public import MeteredParking.Shield
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Shield
namespace Short

variable {m n t h u B : ℕ}


/-- Keep each complete segment and the untested remainder. -/
theorem segment_bound (hm : 0 < m) (E : Finset (Fin h → Fin n))
    (ok : ∀ w ∈ E, ∀ b : ℕ, ∀ hb : (b+1)*m ≤ h, Safe t
      (fun i : Fin m => w ⟨b*m+i.val, by rw [Nat.succ_mul] at hb; omega⟩)) :
    E.card ≤ (total m n t)^(h/m) * n^(h%m) := by
  have len : h/m*m + h%m = h := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hb (b : Fin (h/m)) : (b.val+1)*m ≤ h :=
    (Nat.le_div_iff_mul_le hm).mp b.isLt
  let f : E → (Fin (h/m) → {a : Fin m → Fin n // Safe t a}) × (Fin (h%m) → Fin n) :=
    fun w => (fun b => ⟨_, ok w.val w.property b.val (hb b)⟩,
      fun j => w.val ⟨h/m*m+j.val, by omega⟩)
  have inj : Function.Injective f := by
    intro v w e
    apply Subtype.ext
    funext i
    by_cases hi : i.val < h/m*m
    · let b : Fin (h/m) := ⟨i.val / m, (Nat.div_lt_iff_lt_mul hm).mpr hi⟩
      let j : Fin m := ⟨i.val % m, Nat.mod_lt _ hm⟩
      have he := congrFun (congrArg (fun x => (x.1 b).val) e) j
      have hs : b.val * m + j.val = i.val := by
        change i.val / m * m + i.val % m = i.val
        rw [Nat.mul_comm, Nat.div_add_mod]
      change v.val ⟨b.val * m + j.val, by omega⟩ = w.val ⟨b.val * m + j.val, by omega⟩ at he
      have heq : (⟨b.val*m+j.val, by omega⟩ : Fin h) = i := Fin.ext hs
      rwa [heq] at he
    · have he := congrFun (congrArg Prod.snd e) ⟨i.val - h/m*m, by omega⟩
      change v.val ⟨h/m*m+(i.val-h/m*m), by omega⟩ = w.val ⟨h/m*m+(i.val-h/m*m), by omega⟩ at he
      have heq : (⟨h/m*m+(i.val-h/m*m), by omega⟩ : Fin h) = i := Fin.ext (by dsimp; omega)
      rwa [heq] at he
  simpa only [total, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_finsetCard] using
    Nat.card_le_card_of_injective f inj

private theorem exponent_bound (hm : 0 < m) (hmh : m ≤ h) (hn : 0 < n)
    (hnuh : n ≤ 4*(u+1)*h) (B : ℕ) :
    (B : ℝ) + 1 ≤ ((h/m : ℕ) : ℝ) * (8*((u:ℝ)+1)*((B:ℝ)+1)*(m:ℝ)/n) := by
  have hp := Nat.div_pos hmh hm
  have hl : h ≤ 2 * (h/m) * m := by
    have H := Nat.lt_div_mul_add (a := h) hm
    have H' := Nat.mul_le_mul_right m hp
    rw [two_mul, Nat.add_mul]
    omega
  have hq : n ≤ 8*(u+1)*(h/m)*m := by
    calc
      n ≤ 4*(u+1)*h := hnuh
      _ ≤ 4*(u+1)*(2*(h/m)*m) := Nat.mul_le_mul_left _ hl
      _ = _ := by ring
  have hq' : (n : ℝ) ≤ 8*((u : ℝ)+1)*((h/m : ℕ) : ℝ)*m := by exact_mod_cast hq
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hn)]
  calc
    _ ≤ ((B : ℝ)+1) * (8*((u : ℝ)+1)*((h/m : ℕ) : ℝ)*m) :=
      mul_le_mul_of_nonneg_left hq' (by positivity)
    _ = _ := by ring

/-- Turn a long-block lower bound into a short-word lower bound by packing
disjoint tested words and cancelling the unrestricted remainder. -/
theorem short_bound (hm : 0 < m) (hmh : m ≤ h) (hn : 0 < n)
    (hnuh : n ≤ 4*(u+1)*h) (E : Finset (Fin h → Fin n))
    (ok : ∀ w ∈ E, ∀ b : ℕ, ∀ hb : (b+1)*m ≤ h, Safe t
      (fun i : Fin m => w ⟨b*m+i.val, by rw [Nat.succ_mul] at hb; omega⟩))
    (h1 : (n : ℝ)^h * 2 ≤ ((n-B : ℕ):ℝ)^h * Real.exp ((B:ℝ)+1))
    (h2 : (n-B)^h ≤ 2*E.card) :
    (n:ℝ)^m ≤ (total m n t : ℝ) * Real.exp (8*((u:ℝ)+1)*((B:ℝ)+1)*(m:ℝ)/n) := by
  have hp := Nat.div_pos hmh hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2' : ((n-B : ℕ):ℝ)^h ≤ 2 * (E.card : ℝ) := by exact_mod_cast h2
  have he : (E.card : ℝ) ≤ (total m n t : ℝ)^(h/m) * (n:ℝ)^(h%m) := by
    exact_mod_cast segment_bound hm E ok
  have h3 : (n : ℝ)^h ≤ (E.card : ℝ)*Real.exp ((B:ℝ)+1) := by
    have h4 := h1.trans (mul_le_mul_of_nonneg_right h2' (Real.exp_nonneg _))
    linarith
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hp) (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hn' (h%m))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, mul_pow, ← Real.exp_natCast_mul]
  calc
    _ ≤ (E.card : ℝ)*Real.exp ((B:ℝ)+1) := h3
    _ ≤ ((total m n t : ℝ)^(h/m) * (n:ℝ)^(h%m)) *
        Real.exp (((h/m : ℕ):ℝ) * (8*((u:ℝ)+1)*((B:ℝ)+1)*(m:ℝ)/n)) :=
      mul_le_mul he (Real.exp_le_exp.mpr (exponent_bound hm hmh hn hnuh B))
        (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

end Short
