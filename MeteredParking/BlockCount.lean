module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Abel

@[expose] public section

open Finset
open scoped Classical

namespace BlockCount

/-- First-free parking, with sites numbered from zero. -/
def Success {m n : ℕ} (s : ℕ) (a : Fin m → Fin n) : Prop :=
  ∃ y : Fin m → ℕ, (∀ i, (a i).val ≤ y i ∧ y i < n) ∧
    (∀ i j : Fin m, i.val < j.val → j.val ≤ i.val + s → y i ≠ y j) ∧
    (∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
      ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + s ∧ y j = z)

/-- A block only needs an injective choice of sites weakly above its preferences. -/
def Fits {m n : ℕ} (a : Fin m → Fin n) : Prop :=
  ∃ y : Fin m → ℕ, (∀ i, (a i).val ≤ y i ∧ y i < n) ∧ Function.Injective y

private theorem gap_count {m : ℕ} (a : Fin m → ℕ) (H : Finset ℕ)
    (gaps : ∀ x ∈ H, ∀ l ≤ x,
      #{i | l ≤ a i ∧ a i ≤ x} ≤ x - l)
    (x : ℕ) (hx : x ∈ H) (ht : ∀ y ∈ H, y ≤ x) :
    #{i | a i ≤ x} + #H ≤ x + 1 := by
  induction H using Finset.strongInductionOn generalizing x with
  | _ H ih =>
    have he := card_erase_of_mem hx
    have hn : 0 < #H := card_pos.mpr ⟨x, hx⟩
    by_cases h : (H.erase x).Nonempty
    · let y := (H.erase x).max' h
      have hy : y ∈ H.erase x := max'_mem _ h
      have hlt : y < x := lt_of_le_of_ne (ht y (mem_erase.mp hy).2) (mem_erase.mp hy).1
      have hp := ih _ (erase_ssubset hx)
        (fun z hz => gaps z (mem_of_mem_erase hz)) y hy (fun z hz => le_max' _ _ hz)
      have hg := gaps x hx (y+1) hlt
      have hsplit := card_filter_add_card_filter_not (s := univ.filter fun i => a i ≤ x)
        (fun i => a i ≤ y)
      have hs : #{i | a i ≤ y} + #{i | y+1 ≤ a i ∧ a i ≤ x} = #{i | a i ≤ x} := by
        rw [← hsplit]
        congr 2 <;> ext i <;> simp only [mem_filter, mem_univ, true_and] <;> omega
      omega
    · have hz : #(H.erase x) = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
      have hg := gaps x hx 0 (Nat.zero_le _)
      simp only [Nat.zero_le, true_and, Nat.sub_zero] at hg
      omega

private def shape {s n : ℕ} (a : Fin (s+1) → Fin n) (i : Fin s) : Fin (n+1) :=
  (a i.succ).castSucc - (a 0).castSucc

private def shift {s n : ℕ} (r a : Fin (s+1) → Fin n) : Fin (n+1) :=
  (a 0).castSucc - (r 0).castSucc

private def pivot {s n : ℕ} (r a : Fin (s+1) → Fin n) : ℕ :=
  n - (shift r a).val

private theorem translate {s n : ℕ} {r a : Fin (s+1) → Fin n}
    (h : shape a = shape r) (i : Fin (s+1)) :
    (a i).castSucc = (r i).castSucc + shift r a := by
  unfold shift
  cases i using Fin.cases with
  | zero => abel
  | succ j =>
    have he := congrFun h j
    unfold shape at he
    calc
      _ = ((a j.succ).castSucc - (a 0).castSucc) + (a 0).castSucc := by abel
      _ = _ := by rw [he]; abel

private theorem pivot_gap {s n : ℕ} {r a : Fin (s+1) → Fin n}
    (ha : Fits a) (h : shape a = shape r) (l : ℕ) (_hl : l ≤ pivot r a) :
    #{i | l ≤ (r i).val ∧ (r i).val ≤ pivot r a} ≤ pivot r a - l := by
  obtain ⟨y, hy, hi⟩ := ha
  suffices #{i | l ≤ (r i).val ∧ (r i).val ≤ pivot r a} ≤ #(Ico (l + (shift r a).val) n) by
    rw [Nat.card_Ico] at this
    unfold pivot at *
    omega
  apply card_le_card_of_injOn y _ (hi.injOn)
  intro i hi
  obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
  have ht := congrArg Fin.val (translate h i)
  unfold pivot at h2
  change (a i).val = ((r i).val + (shift r a).val) % (n+1) at ht
  rw [Nat.mod_eq_of_lt (by omega)] at ht
  have := hy i
  exact mem_Ico.mpr (by omega)

private theorem fiber_bound {s n : ℕ}
    (F : Finset {a : Fin (s+1) → Fin n // Fits a})
    (eqs : ∀ a ∈ F, ∀ b ∈ F, shape a.val = shape b.val) : #F ≤ n - s := by
  by_cases h : F.Nonempty
  · obtain ⟨r, hr⟩ := h
    let p := fun a : {a : Fin (s+1) → Fin n // Fits a} => pivot r.val a.val
    let H := F.image p
    have hp : #H = #F := by
      apply card_image_iff.mpr
      intro a ha b hb hab
      change pivot r.val a.val = pivot r.val b.val at hab
      unfold pivot at hab
      have hs : shift r.val a.val = shift r.val b.val := Fin.ext (by omega)
      exact Subtype.ext (funext fun i => Fin.castSucc_injective n (by
        rw [translate (eqs a ha r hr), translate (eqs b hb r hr), hs]))
    have hn : n ∈ H := mem_image.mpr ⟨r, hr, by simp [p, pivot, shift]⟩
    have ht : ∀ x ∈ H, x ≤ n := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact Nat.sub_le _ _
    have gaps : ∀ x ∈ H, ∀ l ≤ x,
        #{i | l ≤ (r.val i).val ∧ (r.val i).val ≤ x} ≤ x - l := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact pivot_gap a.property (eqs a ha r hr)
    have hg := gap_count (fun i => (r.val i).val) H gaps n hn ht
    have hf : (univ.filter fun i => (r.val i).val ≤ n) = univ :=
      filter_true_of_mem fun i _ => Nat.le_of_lt (r.val i).isLt
    rw [hf, card_univ, Fintype.card_fin, hp] at hg
    omega
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

private theorem sum_bound {α : Type} (S : Finset α) (f : α → ℕ) (k : ℕ)
    (h : ∀ b, f b ≤ k) : ∑ b ∈ S, f b ≤ k * #S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add ih (h a)

/-- A circular difference word admits at most n-s linearly feasible rotations. -/
theorem pollak_bound (n s : ℕ) :
    Nat.card {a : Fin (s+1) → Fin n // Fits a} ≤ (n-s) * (n+1)^s := by
  let f := fun a : {a : Fin (s+1) → Fin n // Fits a} => shape a.val
  let S := (univ : Finset {a : Fin (s+1) → Fin n // Fits a})
  let T := (univ : Finset (Fin s → Fin (n+1)))
  have hf : Set.MapsTo f S T := fun a _ => mem_univ _
  rw [Nat.card_eq_fintype_card, ← card_univ, card_eq_sum_card_fiberwise hf]
  have ht : #T = (n+1)^s := by simp [T]
  rw [← ht]
  apply sum_bound
  intro b
  apply fiber_bound
  intro a ha c hc
  exact (mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm

/-- Dropping the first-free condition allows restriction to a suffix without any
assumption on the vehicles that arrived before that suffix. -/
def Relaxed {m n : ℕ} (s : ℕ) (a : Fin m → Fin n) : Prop :=
  ∃ y : Fin m → ℕ, (∀ i, (a i).val ≤ y i ∧ y i < n) ∧
    ∀ i j : Fin m, i.val < j.val → j.val ≤ i.val + s → y i ≠ y j

private theorem split_bound (m n s : ℕ) :
    Nat.card {a : Fin (s+1+m) → Fin n // Relaxed s a} ≤
      Nat.card {a : Fin (s+1) → Fin n // Fits a} *
        Nat.card {a : Fin m → Fin n // Relaxed s a} := by
  let A := {a : Fin (s+1+m) → Fin n // Relaxed s a}
  have left : ∀ a : A, Fits (fun i : Fin (s+1) => a.val (i.castAdd m)) := by
    intro a
    obtain ⟨y, hy, hi⟩ := a.property
    refine ⟨fun i => y (i.castAdd m), fun i => hy _, ?_⟩
    intro i j he
    change y (i.castAdd m) = y (j.castAdd m) at he
    rcases lt_trichotomy i.val j.val with hij|hij|hij
    · exact False.elim (hi _ _ hij (by simp; omega) he)
    · exact Fin.ext hij
    · exact False.elim (hi _ _ hij (by simp; omega) he.symm)
  have right : ∀ a : A, Relaxed s (fun i : Fin m => a.val (i.natAdd (s+1))) := by
    intro a
    obtain ⟨y, hy, hi⟩ := a.property
    refine ⟨fun i => y (i.natAdd (s+1)), fun i => hy _, ?_⟩
    intro i j hij hdist
    exact hi _ _ (by simp; omega) (by simp; omega)
  let f : A → {a : Fin (s+1) → Fin n // Fits a} × {a : Fin m → Fin n // Relaxed s a} :=
    fun a => (⟨_, left a⟩, ⟨_, right a⟩)
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  intro a b he
  apply Subtype.ext
  funext i
  cases i using Fin.addCases with
  | left j => exact congrFun (congrArg (fun z => z.1.val) he) j
  | right j => exact congrFun (congrArg (fun z => z.2.val) he) j

theorem relaxed_bound (m n s : ℕ) :
    Nat.card {a : Fin m → Fin n // Relaxed s a} ≤
      ((n-s)*(n+1)^s)^(m/(s+1)) * n^(m%(s+1)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases ht : m < s+1
    · rw [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, pow_zero, one_mul]
      have h := Nat.card_le_card_of_injective
        (Subtype.val : {a : Fin m → Fin n // Relaxed s a} → Fin m → Fin n)
        Subtype.val_injective
      rwa [Nat.card_fun, Nat.card_fin, Nat.card_fin] at h
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt ht)
      rw [Nat.add_div_left _ (Nat.succ_pos _), Nat.add_mod_left, pow_succ', mul_assoc]
      exact (split_bound r n s).trans <| Nat.mul_le_mul (pollak_bound n s) (ih r (by omega))

/-- Every successful word obeys the product bound, including all residual lengths. -/
theorem block_bound (m n s : ℕ) :
    Nat.card {a : Fin m → Fin n // Success s a} ≤
      ((n-s)*(n+1)^s)^(m/(s+1)) * n^(m%(s+1)) := by
  let f : {a : Fin m → Fin n // Success s a} → {a : Fin m → Fin n // Relaxed s a} :=
    fun a => ⟨a.val, by
      obtain ⟨y, hy, hi, _⟩ := a.property
      exact ⟨y, hy, hi⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    have hv := congrArg Subtype.val h
    exact Subtype.ext hv
  exact (Nat.card_le_card_of_injective f hf).trans (relaxed_bound m n s)

end BlockCount
