module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
namespace WordModel
variable {m n s t : ℕ} {a : Fin m → Fin n}
/-- Unbounded outcomes obey rightward movement, active distinctness and a witness for every skipped site. -/
def Trace (t : ℕ) (a : Fin m → Fin n) (y : Fin m → ℕ) : Prop :=
  (∀ i, (a i).val ≤ y i) ∧
  (∀ i j : Fin m, i.val < j.val → j.val ≤ i.val + t → y i ≠ y j) ∧
  (∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
    ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z)
/-- Existence of first-free outcomes on the n-site street, using zero-based indices. -/
def Success (t : ℕ) (a : Fin m → Fin n) : Prop :=
  ∃ y : Fin m → ℕ, (∀ i, (a i).val ≤ y i ∧ y i < n) ∧
  (∀ i j : Fin m, i.val < j.val → j.val ≤ i.val + t → y i ≠ y j) ∧
  (∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
    ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z)
/-- Number of successful preference words for a single meter. -/
noncomputable def count (m n t : ℕ) : ℕ :=
  Nat.card {a : Fin m → Fin n // Success t a}
theorem success_iff : Success t a ↔ ∃ y, Trace t a y ∧ ∀ i, y i < n := by sorry
theorem existsUnique_trace (t : ℕ) (a : Fin m → Fin n) : ∃! y, Trace t a y := by sorry
theorem early_image {y z : Fin m → ℕ} (hy : Trace t a y) (hz : Trace s a z)
    (i : Fin m) (hi : i.val ≤ s) : ∃ j : Fin m, j.val ≤ i.val ∧ z j = y i := by sorry
theorem success_of_short (h : m ≤ s + 1) (ha : Success s a) : Success t a := by sorry
theorem count_short (h : m ≤ s + 1) : count m n s ≤ count m n t := by sorry
theorem count_initial (h : m ≤ s + 1) (g : m ≤ t + 1) :
    count m n s = count m n t := by sorry
theorem displacement {y : Fin m → ℕ} (hy : Trace t a y) (i : Fin m) :
    y i ≤ (a i).val + t := by sorry
theorem success_of_low (h : ∀ i, (a i).val + t < n) : Success t a := by sorry
theorem first_capacity (h : Success s a) (k b : ℕ) (hk : k ≤ m) (hs : k ≤ s+1)
    (hb : ∀ i : Fin m, i.val < k → b ≤ (a i).val) : k ≤ n - b := by sorry
theorem constant_witness (ht : t < n) (hs : t < s) (hm : t+2 ≤ m) :
    ∃ a : Fin m → Fin n, (∀ i, (a i).val = n-t-1) ∧ Success t a ∧ ¬ Success s a := by sorry
theorem count_strict_short (hm : m ≤ s + 1) (ht : t < n) (hl : t+2 ≤ m) :
    count m n s < count m n t := by sorry
theorem impossible (hn : n ≤ s) (hm : n < m) : ¬ Success s a := by sorry
theorem count_zero (hn : n ≤ s) (hm : n < m) : count m n s = 0 := by sorry
theorem strict_short_iff (hm : m ≤ s + 1) :
    count m n s < count m n t ↔ t < n ∧ t+2 ≤ m := by sorry
theorem comparison_full (ht : t < s) (hn : n ≤ s) :
    count m n s ≤ count m n t ∧
    (count m n s < count m n t ↔ t < n ∧ t+2 ≤ m) := by sorry
theorem comparison_zero (hs : 0 < s) :
    count m n s ≤ count m n 0 ∧
    (count m n s < count m n 0 ↔ 0 < n ∧ 2 ≤ m) := by sorry
end WordModel

namespace BlockCount
open Finset
open scoped Classical
/-- Successful first-free assignment, in the block-counting notation. -/
def Success {m n : ℕ} (s : ℕ) (a : Fin m → Fin n) : Prop :=
  ∃ y : Fin m → ℕ, (∀ i, (a i).val ≤ y i ∧ y i < n) ∧
    (∀ i j : Fin m, i.val < j.val → j.val ≤ i.val + s → y i ≠ y j) ∧
    (∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
      ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + s ∧ y j = z)
/-- An injection into parking sites weakly to the right of each preference. -/
def Fits {m n : ℕ} (a : Fin m → Fin n) : Prop :=
  ∃ y : Fin m → ℕ, (∀ i, (a i).val ≤ y i ∧ y i < n) ∧ Function.Injective y
theorem pollak_bound (n s : ℕ) :
    Nat.card {a : Fin (s+1) → Fin n // Fits a} ≤ (n-s) * (n+1)^s := by sorry
/-- A rightward assignment that separates cars whose index gap is at most the meter. -/
def Relaxed {m n : ℕ} (s : ℕ) (a : Fin m → Fin n) : Prop :=
  ∃ y : Fin m → ℕ, (∀ i, (a i).val ≤ y i ∧ y i < n) ∧
    ∀ i j : Fin m, i.val < j.val → j.val ≤ i.val + s → y i ≠ y j
theorem relaxed_bound (m n s : ℕ) :
    Nat.card {a : Fin m → Fin n // Relaxed s a} ≤
      ((n-s)*(n+1)^s)^(m/(s+1)) * n^(m%(s+1)) := by sorry
theorem block_bound (m n s : ℕ) :
    Nat.card {a : Fin m → Fin n // Success s a} ≤
      ((n-s)*(n+1)^s)^(m/(s+1)) * n^(m%(s+1)) := by sorry
end BlockCount

namespace Shield
open WordModel
variable {m n t s : ℕ} {a : Fin m → Fin n}
/-- All rightward outcomes with recent blocking witnesses fit, even without requiring distinctness. -/
def Safe (t : ℕ) (a : Fin m → Fin n) : Prop :=
  ∀ y : Fin m → ℕ, (∀ i, (a i).val ≤ y i) →
    (∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
      ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z) →
    ∀ i, y i < n
/-- Number of words safe against all such witnessed outcomes. -/
noncomputable def total (m n t : ℕ) := Nat.card {a : Fin m → Fin n // Safe t a}
/-- The word succeeds for every integer meter at most t. -/
def Every (t : ℕ) (a : Fin m → Fin n) := ∀ r : ℕ, r ≤ t → Success r a
/-- The word succeeds for some integer meter at least s. -/
def SomeLong (s : ℕ) (a : Fin m → Fin n) := ∃ r : ℕ, s ≤ r ∧ Success r a
/-- Cardinality of the intersection of the short-meter sets. -/
noncomputable def common (m n t : ℕ) := Nat.card {a : Fin m → Fin n // Every t a}
/-- Cardinality of the union of the long-meter sets. -/
noncomputable def possible (m n s : ℕ) := Nat.card {a : Fin m → Fin n // SomeLong s a}
theorem safe_every (h : Safe t a) : Every t a := by sorry
theorem include_count {P Q : (Fin m → Fin n) → Prop} (h : ∀ w, P w → Q w) :
    Nat.card {w // P w} ≤ Nat.card {w // Q w} := by sorry
theorem safe_le (m n t : ℕ) : total m n t ≤ common m n t := by sorry
theorem common_le (m n t : ℕ) : common m n t ≤ count m n t := by sorry
theorem le_possible (m n s : ℕ) : count m n s ≤ possible m n s := by sorry
theorem common_anti (m n : ℕ) : Antitone (common m n) := by sorry
theorem possible_anti (m n : ℕ) : Antitone (possible m n) := by sorry
theorem possible_bound (m n t : ℕ) : possible m n t ≤ n^m := by sorry
theorem common_bound (m n t : ℕ) : common m n t ≤ n^m := by sorry
theorem upper (m n s : ℕ) :
    possible m n s ≤ ((n-s)*(n+1)^s)^(m/(s+1))*n^(m%(s+1)) := by sorry
theorem common_initial (h : m ≤ t+1) : common m n t = count m n t := by sorry
theorem possible_initial (h : m ≤ s+1) : possible m n s = count m n s := by sorry
theorem initial (hm : m ≤ s+1) (ht : t < n) (hs : t < s) :
    possible m n s ≤ common m n t ∧ (possible m n s < common m n t ↔ t+2 ≤ m) := by sorry
theorem full (hn : n ≤ s) (ht : t < n) (hm : s+1 < m) :
    possible m n s < common m n t := by sorry
end Shield

namespace Markers
open WordModel Shield
/-- Number of words that succeed at s and fail at q. -/
noncomputable def gap (m n q s : ℕ) :=
  Nat.card {a : Fin m → Fin n // Success s a ∧ ¬ Success q a}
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
      y a = N ∧ y b = N ∧ y c = N+1 ∧ y e = N+2 ∧ (∀ i, i < e → y i < N+2)) := by sorry
theorem lower {m N q s d : ℕ} (hd : 0 < d) (hq : s+6*d ≤ 2*q)
    (hs : q+4*d ≤ s) (hm : q+s+5*d ≤ m) :
    d^4 * Shield.total m N s ≤ gap m (N+2) q s * N^4 := by sorry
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
      y a = N+1 ∧ y b = N+2 ∧ (∀ i, i < b → y i < N+2)) := by sorry
theorem thin {m N q s d : ℕ} (hd : 0 < d) (hq : 10*d ≤ q) (hs : q < s)
    (hg : s ≤ q+d) (hm : 2*q+10*d ≤ m) :
    (s-q)*d^3 * Shield.total m N s ≤ gap m (N+2) q s * N^4 := by sorry
theorem thin_rev {m N q s d : ℕ} (hd : 0 < d) (hq : 10*d ≤ q) (hs : q < s)
    (hg : s ≤ q+d) (hm : 2*q+10*d ≤ m) :
    (s-q)*d^3 * Shield.total m N s ≤ gap m (N+2) s q * N^4 := by sorry
end Markers

namespace Tail
open Finset
theorem moment (h N : ℕ) (I : Finset (Fin N)) (u : ℝ) :
    (∑ a : Fin h → Fin N, Real.exp (u * ((univ.filter fun i => a i ∈ I).card : ℝ))) =
      ((N : ℝ) + (I.card : ℝ) * (Real.exp u - 1)) ^ h := by sorry
theorem bound (h N L : ℕ) (hN : 0 < N) (I : Finset (Fin N)) (hI : I.card = L)
    (u d : ℝ) (hu : 0 < u) :
    (#{a : Fin h → Fin N | d < ((univ.filter fun i => a i ∈ I).card : ℝ)} : ℝ) ≤
      (N : ℝ)^h * Real.exp ((Real.exp u - 1)*h*L/N - u*d) := by sorry
/-- Exponential moment parameter of Lemma 5. -/
noncomputable def rate (u : ℕ) : ℝ := 1 / (2 * ((u : ℝ) + 1))
/-- Decay exponent for the joint distance and length of the test interval. -/
noncomputable def gamma (u A : ℕ) : ℝ := rate u / ((u : ℝ) * A)
theorem rate_pos (u : ℕ) : 0 < rate u := by sorry
theorem gamma_pos {u A : ℕ} (hu : 0 < u) (hA : 0 < A) : 0 < gamma u A := by sorry
theorem coefficient (u A N h : ℕ) (hu : 0 < u) (hA : 2*u+1 ≤ A)
    (hN : 0 < N) (hh : (u+1)*h ≤ N) (L d : ℕ) :
    (Real.exp (rate u)-1)*h*L/N - rate u * (((A : ℝ)*L + d) / ((A : ℝ)*u)) ≤
      -(gamma u A) * ((L : ℝ)+d) := by sorry
theorem violation_bound (u A N h : ℕ) (hu : 0 < u) (hA : 2*u+1 ≤ A)
    (hN : 0 < N) (hh : (u+1)*h ≤ N) (L d : ℕ) (I : Finset (Fin N)) (hI : I.card ≤ L) :
    (#{a : Fin h → Fin N | A*L+d < A*u*(univ.filter fun i => a i ∈ I).card} : ℝ) ≤
      (N : ℝ)^h * Real.exp (-(gamma u A) * ((L : ℝ)+d)) := by sorry
end Tail

namespace BlockLower
variable {m n h k : ℕ}
theorem product_bound (hh : 0 < h) (E : Finset (Fin h → Fin n))
    (P : (Fin m → Fin n) → Prop)
    (good : ∀ a, (∀ b < (m+h-1)/h, ∃ w ∈ E,
      ∀ i : Fin m, i.val / h = b → w ⟨i.val % h, Nat.mod_lt _ hh⟩ = a i) → P a) :
    E.card ^ ((m+h-1)/h) ≤ Nat.card {a // P a} * n ^ (((m+h-1)/h)*h - m) := by sorry
end BlockLower

namespace Flux
open Finset
variable {m n : ℕ}
/-- Cars present immediately after insertion and before release. -/
def window (t : ℕ) (j : Fin m) : Finset (Fin m) :=
  univ.filter fun i => i.val ≤ j.val ∧ j.val ≤ i.val + t
/-- Cars in that window that crossed the cut after the first x sites. -/
def flow (a : Fin m → Fin n) (y : Fin m → ℕ) (t : ℕ) (j : Fin m) (x : ℕ) :=
  (window t j).filter fun i => (a i).val < x ∧ x ≤ y i
/-- Indices in a given set with zero-based preference in the half-open interval from l to x. -/
def demand (a : Fin m → Fin n) (S : Finset (Fin m)) (l x : ℕ) :=
  S.filter fun i => l ≤ (a i).val ∧ (a i).val < x
/-- Time indices assigned to block b. -/
def bucket (f : Fin m → ℕ) (b : ℕ) := univ.filter fun i => f i = b
/-- Weight A in the admissibility condition. -/
def scale (K : ℕ) := 2 * (K+2) * 3^K
/-- Every time block satisfies the demand bound at every test interval. -/
def Good (a : Fin m → Fin n) (f : Fin m → ℕ) (K : ℕ) : Prop :=
  ∀ b l x : ℕ, l < x → x ≤ n →
    scale K * (K+2) * (demand a (bucket f b) l x).card ≤
      scale K * (x-l) + (n-x)
variable {a : Fin m → Fin n} {y f : Fin m → ℕ} {t K : ℕ}
lemma cut (right : ∀ i, (a i).val ≤ y i)
    (first : ∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
        ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z)
    {i : Fin m} {x : ℕ} (hp : (a i).val < x) (hx : x ≤ y i) :
    (flow a y t i x).card + (x - (a i).val) ≤
    (flow a y t i (a i).val).card + (demand a (window t i) (a i).val x).card := by sorry
/-- Members of a set in the k most recent blocks up to block b, assuming block labels at most b. -/
def recent (S : Finset (Fin m)) (f : Fin m → ℕ) (b k : ℕ) :=
  S.filter fun i => b < f i + k
/-- Members whose block label is exactly k steps before b. -/
def layer (S : Finset (Fin m)) (f : Fin m → ℕ) (b k : ℕ) :=
  S.filter fun i => b = f i + k
lemma recent_step (S : Finset (Fin m)) (f : Fin m → ℕ) (b k : ℕ) :
    (recent S f b (k+1)).card ≤ (recent S f b k).card + (layer S f b k).card := by sorry
lemma recent_zero {S : Finset (Fin m)} {b : ℕ} (hb : ∀ i ∈ S, f i ≤ b) :
    recent S f b 0 = ∅ := by sorry
lemma recent_full {S : Finset (Fin m)} {b : ℕ} (hb : ∀ i ∈ S, b < f i + K) :
    recent S f b K = S := by sorry
/-- Monotone time blocks for which a window meets at most K consecutive labels. -/
def Span (f : Fin m → ℕ) (t K : ℕ) : Prop :=
  Monotone f ∧ ∀ (i j : Fin m), i.val ≤ j.val → j.val ≤ i.val + t → f j < f i + K
lemma span_blocks {h : ℕ} (hh : 0 < h) (ht : t+h ≤ K*h) :
    Span (fun i : Fin m => i.val / h) t K := by sorry
lemma window_demand (good : Good a f K) (sp : Span f t K)
    (i : Fin m) {l x : ℕ} (hl : l < x) (hx : x ≤ n) :
    scale K * (K+2) * (demand a (window t i) l x).card ≤
      K * (scale K * (x-l) + (n-x)) := by sorry
lemma arithmetic {A R L X Y Z D b c d : ℕ}
    (layerBound : A * (K+2) * b ≤ A*L + R)
    (windowBound : A * (K+2) * D ≤ K * (A*L + R))
    (budget : 2 * (K+2) * Z ≤ 2 * (K+2) * X + L)
    (cutBound : Y + L ≤ Z + D) (persist : X ≤ Y + d) (step : d ≤ c + b) :
    A*d + R ≤ 3 * (A*c + R) := by sorry
lemma persist {i j : Fin m} {x k : ℕ} (sp : Span f t K)
    (hi : i ∈ layer (flow a y t j x) f (f j) k) :
    (flow a y t j x).card ≤ (flow a y t i x).card +
      (recent (flow a y t j x) f (f j) (k+1)).card := by sorry
lemma peak_bound (good : Good a f K) (sp : Span f t K)
    (right : ∀ i, (a i).val ≤ y i)
    (first : ∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
        ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z)
    (j : Fin m) {x : ℕ} (hx : x ≤ n)
    (peak : ∀ i : Fin m, 2 * (K+2) * (flow a y t i (a i).val).card + (a i).val ≤
      2 * (K+2) * (flow a y t j x).card + x) :
    2 * (K+2) * (flow a y t j x).card + x ≤ n := by sorry
theorem envelope (good : Good a f K) (sp : Span f t K)
    (right : ∀ i, (a i).val ≤ y i)
    (first : ∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
        ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z)
    (j : Fin m) (x : ℕ) (hx : x ≤ n) :
    2 * (K+2) * (flow a y t j x).card + x ≤ n := by sorry
theorem safe (good : Good a f K) (sp : Span f t K)
    (right : ∀ i, (a i).val ≤ y i)
    (first : ∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
        ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z) :
    ∀ i, y i < n := by sorry
end Flux

namespace Metered
open Finset WordModel
variable {m n t K h : ℕ}
/-- Admissibility of a single preference block on n sites. -/
def Admissible (w : Fin h → Fin n) (K : ℕ) : Prop :=
  ∀ l x : ℕ, l < x → x ≤ n →
    Flux.scale K * (K+2) * (Flux.demand w univ l x).card ≤
      Flux.scale K * (x-l) + (n-x)
theorem good_product (hh : 0 < h) (E : Finset (Fin h → Fin n))
    (ok : ∀ w ∈ E, Admissible w K) :
    E.card ^ ((m+h-1)/h) ≤ Nat.card {a : Fin m → Fin n // Flux.Good a (fun i => i.val / h) K}
      * n ^ (((m+h-1)/h)*h - m) := by sorry
theorem block_lower (hh : 0 < h) (ht : t+h ≤ K*h) (E : Finset (Fin h → Fin n))
    (ok : ∀ w ∈ E, Admissible w K) :
    E.card ^ ((m+h-1)/h) ≤ Shield.total m n t * n ^ (((m+h-1)/h)*h - m) := by sorry
theorem upper (m n s : ℕ) : count m n s ≤
    ((n-s)*(n+1)^s)^(m/(s+1)) * n^(m%(s+1)) := by sorry
end Metered

namespace Metered
open Finset
open scoped Classical
variable {m n N h K B : ℕ}
/-- Words violating the interval test for a specified length and right margin. -/
noncomputable def invalid (N n h K : ℕ) (p : ℕ × ℕ) : Finset (Fin h → Fin N) :=
  univ.filter fun a => ∃ l x : ℕ, l < x ∧ x ≤ n ∧ x-l = p.1 ∧ n-x = p.2 ∧
    Flux.scale K * p.1 + p.2 <
      Flux.scale K * (K+2) * (Flux.demand a univ l x).card
/-- Candidate lengths and margins up to n. -/
noncomputable def pairs (n : ℕ) := (range (n+1)) ×ˢ (range (n+1))
/-- Union of the interval violations on a restricted alphabet. -/
noncomputable def failures (N n h K : ℕ) :=
  (pairs n).biUnion (invalid N n h K)
/-- View a smaller alphabet inside the street without changing any preferences. -/
def widen (hle : N ≤ n) (a : Fin h → Fin N) (i : Fin h) : Fin n :=
  ⟨(a i).val,lt_of_lt_of_le (a i).isLt hle⟩
theorem outside (hle : N ≤ n) (a : Fin h → Fin N) (ha : a ∉ failures N n h K) :
    Admissible (widen hle a) K := by sorry
lemma allowed (hle : N ≤ n) (half : 2 * (failures N n h K).card ≤ N^h) :
    ∃ E : Finset (Fin h → Fin n), (∀ w ∈ E, Admissible w K) ∧ N^h ≤ 2 * E.card := by sorry
theorem ratio._proof_1 : (1 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 1
attribute [local instance high] ratio._proof_1 in
/-- Geometric ratio for summing the interval tails. -/
noncomputable def ratio (K : ℕ) := Real.exp (-Tail.gamma (K+2) (Flux.scale K) / 2)
lemma ratio_lt (K : ℕ) : ratio K < 1 := by sorry
attribute [local instance high] ratio._proof_1 in
/-- The condition on the number B of excluded final letters. -/
def Reserve (K B : ℕ) : Prop := 2 * ratio K ^ B ≤ (1 - ratio K)^2
theorem reserve_exists (K : ℕ) : ∃ B, Reserve K B := by sorry
lemma large_scale (hK : 0 < K) : 2*(K+2)+1 ≤ Flux.scale K := by sorry
lemma invalid_bound (hK : 0 < K) (hN : 0 < N) (hh : (K+2+1)*h ≤ N)
    (hB : N+B = n) (p : ℕ × ℕ) :
    ((invalid N n h K p).card : ℝ) ≤ (N : ℝ)^h * ratio K^B * (ratio K^p.1 * ratio K^p.2) := by sorry
lemma geometric (r : ℝ) (hr : 0 < r) (lt : r < 1) (hb : 2*r^B ≤ (1-r)^2)
    (n : ℕ) (W : ℝ) (hw : 0 ≤ W) :
    2 * (∑ p ∈ pairs n, W * r^B * (r^p.1 * r^p.2)) ≤ W := by sorry
theorem half (hK : 0 < K) (hN : 0 < N) (hh : (K+2+1)*h ≤ N)
    (hB : N+B = n) (reserve : Reserve K B) :
    2 * (failures N n h K).card ≤ N^h := by sorry
end Metered

namespace Rates
variable {m n s h B u X Y : ℕ}
theorem cost_block (hB : B < n) (hb : h ≤ n-B) :
    (n:ℝ)^h * 2 ≤ ((n-B : ℕ) : ℝ)^h * Real.exp ((B:ℝ)+1) := by sorry
theorem lower_rate {r q : ℕ} (hB : B < n) (hb : h ≤ n-B)
    (hlen : m ≤ r*h) (hr : r ≤ 8*(u+1)*q)
    (low : (n-B)^(h*r) ≤ 2^r*X*n^(r*h-m)) :
    (n:ℝ)^m ≤ (X:ℝ)*Real.exp (8*((u:ℝ)+1)*((B:ℝ)+1))^q := by sorry
theorem compare_counts {L : ℝ} (hm : s+1 ≤ m) (hs : s < n) (hh : 0 < h)
    (hB : B < n) (hb : h ≤ n-B) (hn : n ≤ 4*(u+1)*h)
    (low : (n-B)^(h*((m+h-1)/h)) ≤ 2^((m+h-1)/h)*X*n^(((m+h-1)/h)*h-m))
    (high : Y ≤ ((n-s)*(n+1)^s)^(m/(s+1))*n^(m%(s+1)))
    (gap : ((n-s : ℕ) : ℝ)*Real.exp (1+(8*((u:ℝ)+1)*((B:ℝ)+1)+L)) < (n:ℝ)) :
    (Y:ℝ) * Real.exp L ^ (m/(s+1)) < (X:ℝ) := by sorry
theorem pad_lower {r E : ℕ} (hE : (n-B)^h ≤ 2*E)
    (prod : E^r ≤ X*n^(r*h-m)) : (n-B)^(h*r) ≤ 2^r*X*n^(r*h-m) := by sorry
end Rates

namespace Metered
open Finset WordModel
variable {m n t s h K B : ℕ}
/-- Integer block parameters and reserve conditions used in Proposition 6. -/
structure Conditions (n t h K B : ℕ) : Prop where
  pos : 0 < K
  block : 0 < h
  reserve : Reserve K B
  room : B < n
  demand : (K+2+1)*h ≤ n-B
  length : n ≤ 4*(K+2+1)*h
  span : t+h ≤ K*h
lemma Conditions.fits (p : Conditions n t h K B) : h ≤ n-B := by sorry
theorem many (p : Conditions n t h K B) :
    ∃ E : Finset (Fin h → Fin n), (∀ w ∈ E, Admissible w K) ∧ (n-B)^h ≤ 2 * E.card := by sorry
theorem padded (p : Conditions n t h K B) (m : ℕ) :
    (n-B)^(h*((m+h-1)/h)) ≤ 2^((m+h-1)/h)*Shield.total m n t*n^(((m+h-1)/h)*h-m) := by sorry
/-- Uniform exponential cost of survival in Proposition 6. -/
noncomputable def cost (K B : ℕ) : ℝ := 8*((↑(K+2 : ℕ) : ℝ)+1)*((B:ℝ)+1)
theorem subword (hK : 0 < K) {w : Fin h → Fin n} (ok : Admissible w K)
    (g : Fin m → Fin h) (inj : Function.Injective g) (t : ℕ) :
    Shield.Safe t (fun i => w (g i)) := by sorry
theorem long_lower (p : Conditions n t h K B) (hm : h ≤ m) :
    (n : ℝ)^m ≤ (Shield.total m n t : ℝ) * Real.exp (cost K B * (m : ℝ) / n) := by sorry
end Metered

namespace Density
theorem choose_size {α : ℝ} {K B n t : ℕ}
    (hK : 5 < ((K+3 : ℕ) : ℝ)*(1-α))
    (hn : 2*(K+3)*(B+K+3) ≤ n) (ht : (t:ℝ) ≤ α*n) :
    ∃ h : ℕ, 0 < h ∧ B < n ∧ (K+2+1)*h ≤ n-B ∧
      n ≤ 4*(K+2+1)*h ∧ t+h ≤ K*h := by sorry
theorem choose_threshold {α : ℝ} (hα : α < 1) (z : ℝ) (hz : 0 < z) :
    ∃ β : ℝ, α < β ∧ β < 1 ∧ ∀ n s : ℕ, β*n ≤ (s:ℝ) → s < n →
      ((n-s : ℕ) : ℝ)*z < (n:ℝ) := by sorry
theorem parameters (α : ℝ) (hα : 0 < α) (hα' : α < 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ B : ℕ, ∃ β : ℝ, α < β ∧ β < 1 ∧
      ∃ n₀ : ℕ, ∀ n t s : ℕ, n₀ ≤ n → (t:ℝ) ≤ α*n → β*n ≤ (s:ℝ) → s < n →
        ∃ h : ℕ, 0 < h ∧ B < n ∧ (K+2+1)*h ≤ n-B ∧ n ≤ 4*(K+2+1)*h ∧
          t+h ≤ K*h ∧ ((n-s : ℕ) : ℝ)*Real.exp (1+8*(((K+2 : ℕ) : ℝ)+1)*((B:ℝ)+1)) < (n:ℝ) := by sorry
end Density

namespace Metered
open WordModel
variable {K B n t s m : ℕ} {α β : ℝ}
theorem parameter_choice (hα : 0 < α) (ha : α < 1) :
    ∃ K B : ℕ, 0 < K ∧ Reserve K B ∧ 5 < ((K+3 : ℕ) : ℝ)*(1-α) := by sorry
theorem setup (hk : 0 < K) (hb : Reserve K B) (ha : 5 < ((K+3 : ℕ) : ℝ)*(1-α))
    (hn : 2*(K+3)*(B+K+3) ≤ n) (ht : (t:ℝ) ≤ α*n) :
    ∃ h, Conditions n t h K B := by sorry
open Shield
theorem simultaneous {L : ℝ} (hα : 0 < α) (ha : α < 1) (hl : 0 < L) :
    ∃ β : ℝ, α < β ∧ β < 1 ∧ ∃ n₀ : ℕ, ∀ n t s m : ℕ, n₀ ≤ n →
      (t:ℝ) ≤ α*n → β*n ≤ (s:ℝ) →
      possible m n s ≤ common m n t ∧ (possible m n s < common m n t ↔ t+2 ≤ m) ∧
      (s+1 < m → (possible m n s:ℝ) * Real.exp L ^ (m/(s+1)) < (common m n t:ℝ)) := by sorry
theorem separated (hα : 0 < α) (ha : α < 1) :
    ∃ β : ℝ, α < β ∧ β < 1 ∧ ∃ n₀ : ℕ, ∀ n t s m : ℕ, n₀ ≤ n →
      (t:ℝ) ≤ α*n → β*n ≤ (s:ℝ) →
      count m n s ≤ count m n t ∧ (count m n s < count m n t ↔ t+2 ≤ m) := by sorry
end Metered

namespace Short
open Shield
variable {m n t h u B : ℕ}
theorem verified_segment_bound (hm : 0 < m) (E : Finset (Fin h → Fin n))
    (ok : ∀ w ∈ E, ∀ b : ℕ, ∀ hb : (b+1)*m ≤ h, Safe t
      (fun i : Fin m => w ⟨b*m+i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (b*m)) ((Nat.succ_mul b m) ▸ hb)⟩)) :
    E.card ≤ (total m n t)^(h/m) * n^(h%m) := by sorry
theorem verified_short_bound (hm : 0 < m) (hmh : m ≤ h) (hn : 0 < n)
    (hnuh : n ≤ 4*(u+1)*h) (E : Finset (Fin h → Fin n))
    (ok : ∀ w ∈ E, ∀ b : ℕ, ∀ hb : (b+1)*m ≤ h, Safe t
      (fun i : Fin m => w ⟨b*m+i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (b*m)) ((Nat.succ_mul b m) ▸ hb)⟩))
    (h1 : (n : ℝ)^h * 2 ≤ ((n-B : ℕ):ℝ)^h * Real.exp ((B:ℝ)+1))
    (h2 : (n-B)^h ≤ 2*E.card) :
    (n:ℝ)^m ≤ (total m n t : ℝ) * Real.exp (8*((u:ℝ)+1)*((B:ℝ)+1)*(m:ℝ)/n) := by sorry
end Short

namespace Metered
open WordModel
theorem lower {m n t h K B : ℕ} (p : Conditions n t h K B) (hm : 0 < m) :
    (n : ℝ)^m ≤ (Shield.total m n t : ℝ) * Real.exp (cost K B * (m : ℝ) / n) := by sorry
theorem safe_lower {α : ℝ} (hα : 0 < α) (ha : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n t m : ℕ, n₀ ≤ n → (t:ℝ) ≤ α*n → 0 < m →
    (n : ℝ)^m ≤ (Shield.total m n t : ℝ) * Real.exp (C * (m : ℝ) / n) := by sorry
theorem uniform_lower {α : ℝ} (hα : 0 < α) (ha : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n t m : ℕ, n₀ ≤ n → (t:ℝ) ≤ α*n → 0 < m →
    (n : ℝ)^m ≤ (count m n t : ℝ) * Real.exp (C * (m : ℝ) / n) := by sorry
end Metered

namespace GapCost
theorem cost._proof_1 : (1 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 1
theorem cost._proof_2 : (3 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 3
attribute [local instance high] cost._proof_1 cost._proof_2 in
/-- Reciprocal factor in the bound for the four distinguished cars. -/
noncomputable def cost (C : ℝ) (D M : ℕ) : ℝ :=
  ((2:ℝ)*D)^4 * Real.exp (2*M*C+4*M)
theorem lower {m N d X Y D M : ℕ} {C : ℝ}
    (hm : m ≤ M*(N+2)) (hn : 2 ≤ N) (hd : N+2 ≤ 2*D*d) (hc : 0 < C)
    (small : (N:ℝ)^m ≤ (X:ℝ)*Real.exp (C * (m:ℝ) / N))
    (inj : d^4 * X ≤ Y * N^4) : ((N:ℝ)+2)^m ≤ (Y:ℝ) * cost C D M := by sorry
end GapCost

namespace Difference
open Shield WordModel Markers
variable {D M n m t s q d h : ℕ}
theorem missing (m n : ℕ) (le : q ≤ s) :
    common m n s + gap m n q s ≤ count m n s := by sorry
theorem extra (m n : ℕ) (le : q ≤ s) :
    count m n q + gap m n q s ≤ possible m n q := by sorry
/-- Spacing and length assumptions in Lemma 10. -/
def Spread (m n q s d : ℕ) : Prop :=
  s+4*d ≤ n ∧ s+6*d ≤ 2*q ∧ q+4*d ≤ s ∧ q+s+5*d ≤ m
theorem positive (hd : 2 ≤ D) (M : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n m q s : ℕ, n₀ ≤ n → m ≤ M*n →
      Spread m n q s (n/D) → (n:ℝ)^m / K ≤ (gap m n q s:ℝ) := by sorry
end Difference

namespace Barrier
open Finset WordModel
variable {n m K h t s b : ℕ} {a : Fin m → Fin n}
/-- No interval ending at or before cut b violates the demand bound measured from b. -/
def Clear (a : Fin m → Fin n) (h K b : ℕ) : Prop :=
  ∀ j l x : ℕ, l < x → x ≤ b →
    Flux.scale K * (K+2) * (Flux.demand a (Flux.bucket (fun i => i.val / h) j) l x).card ≤
      Flux.scale K * (x-l) + (b-x)
theorem below {y : Fin m → ℕ} (hh : 0 < h) (span : s+h ≤ K*h) (ht : t ≤ s)
    (ok : Clear a h K b) (hy : Trace t a y) :
    ∀ i, (a i).val < b → y i < b := by sorry
theorem same (hh : 0 < h) (span : s+h ≤ K*h) (ht : t ≤ s) (hb : b ≤ n)
    (ok : Clear a h K b)
    (no : ∀ i j : Fin m, i.val + t < j.val → j.val ≤ i.val + s →
      b ≤ (a i).val → b ≤ (a j).val → False) :
    WordModel.Success t a ↔ WordModel.Success s a := by sorry
end Barrier

namespace Pairs
open Finset
/-- Words with a relevant pair among preferences at depth at most W. -/
def bad (m n t s W : ℕ) : Finset (Fin m → Fin n) :=
  univ.filter fun a => ∃ i j : Fin m, i.val+t < j.val ∧ j.val ≤ i.val+s ∧
    n ≤ (a i).val + W ∧ n ≤ (a j).val + W
theorem bound (m n t s W : ℕ) :
    (bad m n t s W).card * n^2 ≤ n^m * m * (s-t) * W^2 := by sorry
end Pairs

namespace Locality
open Finset WordModel
open scoped Classical
/-- Words with at least one success and one failure in the interval of meters. -/
noncomputable def changes (m n t s : ℕ) : Finset (Fin m → Fin n) :=
  univ.filter fun a => ∃ r u : ℕ, t ≤ r ∧ r ≤ s ∧ t ≤ u ∧ u ≤ s ∧
    Success r a ∧ ¬ Success u a
/-- Words for which none of the selected cuts is clear. -/
noncomputable def closed (m n h K W J : ℕ) : Finset (Fin m → Fin n) :=
  univ.filter fun a => ∀ j < J, ¬ Barrier.Clear a h K (n-j*W)
theorem subset {m n h K W J t s : ℕ} (hh : 0 < h) (span : s+h ≤ K*h) :
    changes m n t s ⊆ closed m n h K W J ∪ Pairs.bad m n t s (J*W) := by sorry
end Locality

namespace Far
open Finset Metered
open scoped Classical
variable {n h K b W : ℕ}
/-- Blocks violating a test whose left endpoint is at distance at least W from cut b. -/
noncomputable def bad (n h K b W : ℕ) : Finset (Fin h → Fin n) :=
  univ.filter fun w => ∃ l x : ℕ, l < x ∧ x ≤ b ∧ W ≤ b-l ∧
    Flux.scale K * (x-l) + (b-x) < Flux.scale K * (K+2) * (Flux.demand w univ l x).card
theorem bound (hk : 0 < K) (hn : 0 < n) (hh : (K+3)*h ≤ n) (hb : b ≤ n) (W : ℕ) :
    ((bad n h K b W).card:ℝ) ≤ (n:ℝ)^h * Metered.ratio K ^ W / (1-Metered.ratio K)^2 := by sorry
end Far

namespace Screen
open Finset
open scoped Classical
open Metered
variable {m n b h t K B W M : ℕ}
/-- Failure of a demand test within the band of width W ending at cut b. -/
noncomputable def crowded (m n h K W b : ℕ) : Finset (Fin m → Fin n) :=
  univ.filter fun a => ∃ j l x : ℕ, l < x ∧ x ≤ b ∧ b ≤ l+W ∧
    Flux.scale K * (x-l) + (b-x) <
      Flux.scale K * (K+2) * (Flux.demand a (Flux.bucket (fun i => i.val / h) j) l x).card
theorem blocks (p : Conditions n t h K B) (hm : m ≤ M*n) :
    (m+h-1)/h ≤ 8*(K+2+1)*M := by sorry
/-- Upper bound on the probability of failure for a single cut. -/
noncomputable def loss (K B M : ℕ) := 1 - 1 / Real.exp (cost K B)^M
theorem below (K B M : ℕ) : loss K B M < 1 := by sorry
theorem nonneg (K B M : ℕ) : 0 ≤ loss K B M := by sorry
theorem probability (p : Conditions n t h K B) (hm : m ≤ M*n) (hb : b ≤ n) (W : ℕ) :
    ((crowded m n h K W b).card:ℝ) ≤ (n:ℝ)^m * loss K B M := by sorry
end Screen

namespace Pad
open Finset
open scoped Classical
variable {m n h j : ℕ}
/-- Words for which every completion of block j lies in the given bad set. -/
noncomputable def lift (m h j : ℕ) (B : Finset (Fin h → Fin n)) (hh : 0 < h) :
    Finset (Fin m → Fin n) :=
  univ.filter fun a => ∀ w : Fin h → Fin n,
    (∀ i : Fin m, i.val / h = j → w ⟨i.val % h, Nat.mod_lt _ hh⟩ = a i) → w ∈ B
theorem bound {m h j n : ℕ} (_hn : 0 < n) (hh : 0 < h) (B : Finset (Fin h → Fin n)) :
    (lift m h j B hh).card * n^h ≤ B.card * n^m := by sorry
end Pad

namespace Negative
open Finset
variable {m n : ℕ}
/-- Membership persists when entries in the specified set of letters are retained at their indices. -/
def Up (A : Finset (Fin m → Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ w ∈ A, ∀ v : Fin m → Fin n, (∀ i, w i ∈ I → v i = w i) → v ∈ A
theorem correlation {A B : Finset (Fin m → Fin n)} {I J : Finset (Fin n)}
    (ha : Up A I) (hb : Up B J) (dis : Disjoint I J) :
    (A ∩ B).card * n^m ≤ A.card * B.card := by sorry
end Negative

namespace Bands
open Finset
open scoped Classical
variable {n m W J : ℕ}
/-- Sites within W positions immediately to the left of the cut. -/
def band (n b W : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => i.val < b ∧ b ≤ i.val+W)
theorem bound {n m W J : ℕ} {r : ℝ} (hn : 0 < n) (hw : J*W ≤ n) (hr : 0 ≤ r)
    (E : ℕ → Finset (Fin m → Fin n))
    (up : ∀ b ≤ n, Negative.Up (E b) (band n b W))
    (size : ∀ b ≤ n, ((E b).card:ℝ) ≤ (n:ℝ)^m * r) :
    ((univ.filter (fun a : Fin m → Fin n => ∀ j < J, a ∈ E (n-j*W))).card:ℝ) ≤
      (n:ℝ)^m * r^J := by sorry
end Bands

namespace Windows
open Finset Metered Screen
open scoped Classical
variable {m n s K B M h W J b : ℕ}
lemma up (b : ℕ) : Negative.Up (crowded m n h K W b) (Bands.band n b W) := by sorry
theorem bound (p : Conditions n s h K B) (hm : m ≤ M*n) (hw : J*W ≤ n) :
    ((univ.filter (fun a : Fin m → Fin n =>
      ∀ j < J, ¬ Barrier.Clear a h K (n-j*W))).card:ℝ) ≤
      (n:ℝ)^m * loss K B M ^ J +
      (n:ℝ)^m * ((J:ℝ) * (↑(8*(K+2+1)*M : ℕ) : ℝ) *
        (ratio K ^ W / (1-ratio K)^2)) := by sorry
end Windows

namespace Small
theorem choose (K B M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ J W : ℕ, ∃ δ : ℝ, 0 < δ ∧ Screen.loss K B M ^ J ≤ ε ∧
      (J:ℝ) * (↑(8*(K+2+1)*M : ℕ) : ℝ) *
        (Metered.ratio K ^ W / (1-Metered.ratio K)^2) ≤ ε ∧
      ∀ m n t s : ℕ, 0 < n → m ≤ M*n → (s:ℝ) ≤ (t:ℝ)+δ*n →
        ((Pairs.bad m n t s (J*W)).card:ℝ) ≤ (n:ℝ)^m * ε := by sorry
end Small

namespace Stability
open Finset WordModel Shield Metered Locality
open scoped Classical
variable {m n t s : ℕ} {α ε : ℝ}
theorem stable (ha : 0 < α) (hu : α < 1) (M : ℕ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n m t s : ℕ, n₀ ≤ n → m ≤ M*n →
      (s:ℝ) ≤ α*n → (s:ℝ) ≤ t+δ*n →
      ((changes m n t s).card:ℝ) ≤ (n:ℝ)^m * ε := by sorry
theorem common_drop (le : t ≤ s) (m n : ℕ) :
    common m n t ≤ common m n s + (changes m n t s).card := by sorry
theorem possible_drop (le : t ≤ s) (m n : ℕ) :
    possible m n t ≤ possible m n s + (changes m n t s).card := by sorry
end Stability

namespace Near
open Shield WordModel Markers Difference Stability
variable {ε : ℝ}
theorem obstruction (he : 0 < ε) (he' : ε < 1) (M : ℕ) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n m t s : ℕ, n₀ ≤ n → m ≤ M*n →
      ε*n ≤ (t:ℝ) → t ≤ s → (s:ℝ)+ε*n ≤ n → (s:ℝ) ≤ t+δ*n →
      (3*(s:ℝ)+2*ε*n ≤ 2*(m:ℝ) →
        (common m n t:ℝ) + (n:ℝ)^m*c ≤ count m n s) ∧
      (2*(t:ℝ)+ε*n ≤ m →
        (count m n t:ℝ) + (n:ℝ)^m*c ≤ possible m n s) := by sorry
end Near

namespace Preserve
open Finset
theorem clear {m n h K b : ℕ} (a : Fin m → Fin n) (i k : Fin m) (he : i.val/h = k.val/h) :
    Barrier.Clear (a ∘ Equiv.swap i k) h K b ↔ Barrier.Clear a h K b := by sorry
theorem high {m n : ℕ} (a : Fin m → Fin n) (i k : Fin m) (L : ℕ) :
    (Finset.univ.filter fun j => n ≤ ((a ∘ Equiv.swap i k) j).val + L).card =
    (Finset.univ.filter fun j => n ≤ (a j).val + L).card := by sorry
end Preserve

namespace Capacity
open Finset
theorem bound {m n r h H L : ℕ} {a : Fin m → Fin n}
    (good : WordModel.Success r a) (hh : 0 < h) (ht : h ≤ r) (hm : (m+h-1)/h ≤ H) :
    (univ.filter fun i => n ≤ (a i).val + L).card ≤ H * L := by sorry
end Capacity

namespace Swap
open Finset
/-- Arrival indices with preference among the last L positions. -/
def high {m n : ℕ} (a : Fin m → Fin n) (L : ℕ) : Finset (Fin m) :=
  univ.filter fun i => n ≤ (a i).val + L
theorem bound {m n t s L P h : ℕ} {A E : Finset (Fin m → Fin n)}
    (wit : ∀ a ∈ A, ∃ i j : Fin m, i.val+t < j.val ∧ j.val ≤ i.val+s ∧
      ∃ f : Fin h → Fin m, Function.Injective f ∧
        ∀ u, let b := a ∘ Equiv.swap i (f u)
             b ∈ E ∧ (high b L).card ≤ P ∧ f u ∈ high b L ∧ j ∈ high b L) :
    A.card*h ≤ E.card * P^2 * (s-t) := by sorry
end Swap

namespace Layers
open Finset Locality
open scoped Classical
variable {m n t s h K H k : ℕ}
/-- A change with first relevant pair depth above k squared and at most the next square. -/
noncomputable def layer (m n t s k : ℕ) :=
  (changes m n t s ∩ Pairs.bad m n t s ((k+1)^2)) \ Pairs.bad m n t s (k*k)
theorem cover (hh : 0 < h) (hs : s+h ≤ K*h) :
    changes m n t s ⊆ (range n).biUnion (layer m n t s) := by sorry
theorem estimate (hh : 0 < h) (hs : s+h ≤ K*h) (ht : h ≤ t) (hm : (m+h-1)/h ≤ H) :
    (layer m n t s k).card * h ≤ (closed m n h K k k).card * (H*(k+1)^2)^2 * (s-t) := by sorry
end Layers

namespace Series
open Finset
theorem bound {x y z : ℝ} (hx : 0 ≤ x) (h1 : x < 1) (hy : 0 ≤ y)
    (h2 : y < 1) (hz : 0 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (∑ k ∈ range N, (x^k + (k:ℝ)*z*y^k)*((k:ℝ)+1)^4) ≤ C := by sorry
end Series

namespace Lipschitz
open Finset Locality Metered Layers
open scoped Classical
variable {m n h K B M t s : ℕ}
lemma layer_bound (p : Conditions n s h K B) (hm : m ≤ M*n) (ht : h ≤ t) (k : ℕ) :
    ((layer m n t s k).card:ℝ) * h ≤
      (n:ℝ)^m * (↑(8*(K+2+1)*M : ℕ) : ℝ)^2 * ((s-t:ℕ):ℝ) *
        ((Screen.loss K B M ^ k + (k:ℝ)*((↑(8*(K+2+1)*M : ℕ) : ℝ)/(1-ratio K)^2) *
        ratio K ^ k)*((k:ℝ)+1)^4) := by sorry
theorem upper {ε : ℝ} (he : 0 < ε) (heu : ε < 1) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n m t s : ℕ, n₀ ≤ n → m ≤ M*n →
      ε*n ≤ (t:ℝ) → (s:ℝ) ≤ (1-ε)*n →
      ((changes m n t s).card:ℝ)*n ≤ (n:ℝ)^m * ((s-t:ℕ):ℝ) * C := by sorry
end Lipschitz

namespace Thin
open Shield
theorem lower {ε : ℝ} (he : 0 < ε) (heu : ε < 1) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ,
    ∀ n m q s Y : ℕ, n₀ ≤ n → m ≤ M*n → ε*n ≤ (q:ℝ) → q < s →
      (s:ℝ) ≤ (1-ε)*n → (s:ℝ) ≤ q+δ*n → 2*(q:ℝ)+ε*n ≤ (m:ℝ) →
      (∀ N d : ℕ, n = N+2 → 0 < d → 10*d ≤ q → s ≤ q+d → 2*q+10*d ≤ m →
        (s-q)*d^3 * Shield.total m N s ≤ Y * N^4) →
      (n:ℝ)^m * ((s-q:ℕ):ℝ) ≤ (Y:ℝ) * (n:ℝ) * C := by sorry
end Thin

namespace Sharp
open Finset Markers Locality WordModel
open scoped Classical
theorem scale {ε : ℝ} (he : 0 < ε) (heu : ε < 1) (M : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∃ n₀ : ℕ,
    ∀ n m t s : ℕ, n₀ ≤ n → m ≤ M*n → ε*n ≤ (t:ℝ) → t < s →
      (s:ℝ) ≤ (1-ε)*n → (s:ℝ) ≤ t+δ*n → 2*(t:ℝ)+ε*n ≤ (m:ℝ) →
      (∀ v u : ℕ, (v=t ∧ u=s ∨ v=s ∧ u=t) →
        (n:ℝ)^m * ((s-t:ℕ):ℝ) * c ≤ (gap m n v u:ℝ) * n ∧
        gap m n v u ≤ (changes m n t s).card) ∧
      ((changes m n t s).card:ℝ)*n ≤ (n:ℝ)^m * ((s-t:ℕ):ℝ) * C := by sorry
end Sharp

namespace Inclusion
open WordModel Finset
variable {m n t s k : ℕ} {a : Fin m → Fin n} {y z : Fin m → ℕ}
theorem short {m n t s : ℕ} {a : Fin m → Fin n}
    (ht : t < s) (hm : m ≤ s+2+max t (s-t)) (h : Success s a) : Success t a := by sorry
end Inclusion

namespace Metered
open Shield WordModel
theorem short_common {m n s t : ℕ} (ht : t < s) (hm : 2*m ≤ 3*s+5)
    {a : Fin m → Fin n} (h : SomeLong s a) : Every t a := by sorry
theorem short_single {m n s t : ℕ} (ht : t < s) (hm : m ≤ s+t+2)
    {a : Fin m → Fin n} (h : SomeLong s a) : Success t a := by sorry
theorem boundary {ε η : ℝ} (he : 0 < ε) (he' : ε < 1) (ha : 0 < η) (M : ℕ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∃ n₀ : ℕ, ∀ n m t s : ℕ, n₀ ≤ n → m ≤ M*n →
      t < s → (s:ℝ)+ε*n ≤ n →
      (2*(m:ℝ) ≤ 3*(s:ℝ)+2*ξ*n →
        (possible m n s:ℝ) ≤ (common m n t:ℝ) + (n:ℝ)^m*η) ∧
      ((m:ℝ) ≤ (s:ℝ)+t+ξ*n →
        (possible m n s:ℝ) ≤ (count m n t:ℝ) + (n:ℝ)^m*η) := by sorry
end Metered

namespace MainResults
open WordModel Shield Markers Metered
theorem separated {α L : ℝ} (ha : 0 < α) (hu : α < 1) (hl : 0 < L) :
    ∃ β : ℝ, α < β ∧ β < 1 ∧ ∃ N : ℕ, ∀ n t s m : ℕ, N ≤ n → 0 < m →
      (t:ℝ) ≤ α*n → β*n ≤ (s:ℝ) →
      count m n s ≤ possible m n s ∧ possible m n s ≤ common m n t ∧
      common m n t ≤ count m n t ∧ (possible m n s < common m n t ↔ t+2 ≤ m) ∧
      (count m n s < count m n t ↔ t+2 ≤ m) ∧
      (s+1 < m → (possible m n s:ℝ) * Real.exp L ^ (m/(s+1)) < (common m n t:ℝ)) := by sorry
theorem nearby {ε : ℝ} (he : 0 < ε) (hu : ε < 1) (M : ℕ) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n m t s : ℕ,
      N ≤ n → m ≤ M*n → ε*n ≤ (t:ℝ) → t < s → (s:ℝ) ≤ (1-ε)*n → (s:ℝ) ≤ t+δ*n →
      (3*(s:ℝ)+2*ε*n ≤ 2*(m:ℝ) → (common m n t:ℝ)+(n:ℝ)^m*c ≤ count m n s) ∧
      (2*(t:ℝ)+ε*n ≤ m →
        (count m n t:ℝ)+(n:ℝ)^m*c ≤ possible m n s ∧
        ∀ v u : ℕ, (v=t ∧ u=s ∨ v=s ∧ u=t) →
          (n:ℝ)^m * ((s-t:ℕ):ℝ) * c ≤ (gap m n v u:ℝ)*n ∧
          (gap m n v u:ℝ)*n ≤ (n:ℝ)^m * ((s-t:ℕ):ℝ) * C) := by sorry
end MainResults

namespace Companion
open Finset Metered Shield WordModel
open scoped Classical
variable {m n t s K h B M b : ℕ}
theorem delete {a : Fin h → Fin n} (good : Admissible a K)
    (f : Fin m → Fin h) (hf : Function.Injective f) : Admissible (a ∘ f) K := by sorry
theorem admissible (hk : 0 < K) (hb : B < n) (hh : (K+3)*h ≤ n-B)
    (res : Reserve K B) :
    let A := Nat.card {w : Fin h → Fin n // Admissible w K}
    ((↑(n-B:ℕ):ℝ)^h / 2 ≤ (A:ℝ)) ∧
    ((n:ℝ)^h * Real.exp (-((B:ℝ)+1)) ≤ (↑(n-B:ℕ):ℝ)^h / 2) := by sorry
theorem crossings {a : Fin m → Fin n} (hh : 0 < h) (ht : t+h ≤ K*h)
    (good : Flux.Good a (fun i => i.val / h) K) :
    Safe t a ∧ ∀ y : Fin m → ℕ, (∀ i, (a i).val ≤ y i) →
    (∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
      ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z) →
    ∀ i x, x ≤ n → 2*(K+2)*(Flux.flow a y t i x).card+x ≤ n := by sorry
theorem clear (p : Conditions n s h K B) (hm : m ≤ M*n) (hb : b ≤ n) :
    (n:ℝ)^m * Real.exp (-((M:ℝ)*cost K B)) ≤
    ((univ.filter fun a : Fin m → Fin n => Barrier.Clear a h K b).card:ℝ) := by sorry
end Companion

namespace Examples
open Markers WordModel Shield
theorem balance (m n t s : ℕ) :
    (count m n t:ℝ) - count m n s = (gap m n s t:ℝ) - gap m n t s := by sorry
theorem adjacent {ε : ℝ} (he : 0 < ε) (he' : ε < 1) (M : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n m t : ℕ, n₀ ≤ n → m ≤ M*n →
      ε*n ≤ (t:ℝ) → (t:ℝ) ≤ (1-ε)*n → 2*(t:ℝ)+ε*n ≤ m →
      ((n:ℝ)^m*c ≤ (count m n (t+1):ℝ) - common m n t ∧
        (count m n (t+1):ℝ) - common m n t ≤ (n:ℝ)^m) ∧
      ((n:ℝ)^m*c ≤ (possible m n (t+1):ℝ) - count m n t ∧
        (possible m n (t+1):ℝ) - count m n t ≤ (n:ℝ)^m) ∧
      ∀ v u : ℕ, (v=t ∧ u=t+1 ∨ v=t+1 ∧ u=t) →
        (n:ℝ)^m*c ≤ (gap m n v u:ℝ)*n ∧ (gap m n v u:ℝ)*n ≤ (n:ℝ)^m*C := by sorry
theorem twice {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n t : ℕ, n₀ ≤ n →
      ε*n ≤ (t:ℝ) → (t:ℝ) ≤ (1-ε)*n →
      ((n:ℝ)^(2*n)*c ≤ (count (2*n) n (t+1):ℝ) - common (2*n) n t ∧
        (count (2*n) n (t+1):ℝ) - common (2*n) n t ≤ (n:ℝ)^(2*n)) ∧
      ((n:ℝ)^(2*n)*c ≤ (possible (2*n) n (t+1):ℝ) - count (2*n) n t ∧
        (possible (2*n) n (t+1):ℝ) - count (2*n) n t ≤ (n:ℝ)^(2*n)) ∧
      ∀ v u : ℕ, (v=t ∧ u=t+1 ∨ v=t+1 ∧ u=t) →
        (n:ℝ)^(2*n)*c ≤ (gap (2*n) n v u:ℝ)*n ∧
        (gap (2*n) n v u:ℝ)*n ≤ (n:ℝ)^(2*n)*C := by sorry
end Examples

namespace Explicit
open Markers Shield
variable {D M n m q s d N B : ℕ} {C : ℝ}
theorem c₀._proof_1 : (1 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 1
theorem c₀._proof_2 : (3 + 1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 3
attribute [local instance high] c₀._proof_1 c₀._proof_2 in
/-- Explicit fraction in the proof of Lemma 10. -/
noncomputable def c₀ (D M : ℕ) (C : ℝ) : ℝ :=
  ((2:ℝ) * D)^(-4:ℤ) * Real.exp (-2*(M:ℝ)*C-4*M)
/-- Hypothesis of uniform survival at density at most one minus the reciprocal of D. -/
def Survival (D B : ℕ) (C : ℝ) : Prop :=
  ∀ n s m : ℕ, B ≤ n → (s:ℝ) ≤ (1-1/(D:ℝ))*n → 0 < m →
    (n:ℝ)^m ≤ (total m n s:ℝ) * Real.exp (C * (m:ℝ)/n)
theorem exists_survival (hd : 2 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℕ, Survival D B C := by sorry
theorem constant_eq (D M : ℕ) (C : ℝ) : c₀ D M C = (GapCost.cost C D M)⁻¹ := by sorry
theorem constant_pos (hd : 2 ≤ D) (M : ℕ) (C : ℝ) : 0 < c₀ D M C := by sorry
theorem four (hd : 2 ≤ D) (hc : 0 < C) (surv : Survival D B C)
    (hn : B+2*D ≤ n) (hm : m ≤ M*n)
    (hs : s+4*(n/D) ≤ n) (hq : s+6*(n/D) ≤ 2*q)
    (hqs : q+4*(n/D) ≤ s) (hms : q+s+5*(n/D) ≤ m) :
    c₀ D M C * (n:ℝ)^m ≤ (gap m n q s:ℝ) := by sorry
theorem both {t : ℕ} (hd : 2 ≤ D) (hc : 0 < C) (surv : Survival D B C)
    (hn : B+2*D ≤ n) (hm : m ≤ M*n)
    (ht : 10*(n/D) ≤ t) (hs : s+4*(n/D) ≤ n) (hts : t < s)
    (hw : s ≤ t+(n/D)) (hms : 2*t+10*(n/D) ≤ m) :
    c₀ D M C * (((s-t:ℕ):ℝ)/n) * (n:ℝ)^m ≤ (gap m n t s:ℝ) ∧
    c₀ D M C * (((s-t:ℕ):ℝ)/n) * (n:ℝ)^m ≤ (gap m n s t:ℝ) := by sorry
end Explicit

namespace Continuity
open Finset Locality Metered Layers
variable {m n h K B M s t W J : ℕ}
theorem finite (p : Conditions n s h K B) (hm : m ≤ M*n) (hw : J*W ≤ n) (t : ℕ) :
    ((changes m n t s).card:ℝ) / (n:ℝ)^m ≤
      Screen.loss K B M ^ J + (J:ℝ) * (↑(8*(K+3)*M : ℕ) : ℝ) * ratio K ^ W /
        (1-ratio K)^2 + (m:ℝ) * ((s-t:ℕ):ℝ) * (((J:ℝ)*W)/n)^2 := by sorry
/-- Geometric tail at depth k weighted by the number of possible rank pairs. -/
noncomputable def term (K B M k : ℕ) : ℝ :=
  (Screen.loss K B M ^ k + (k:ℝ)*((↑(8*(K+3)*M : ℕ) : ℝ)/(1-ratio K)^2) *
    ratio K ^ k)*((k:ℝ)+1)^4
/-- The summed linear bound of Section 5 including its prefactor. -/
noncomputable def constant (K B M : ℕ) : ℝ :=
  (↑(4*(K+3) : ℕ) : ℝ) * (↑(8*(K+3)*M : ℕ) : ℝ)^2 * ∑' k, term K B M k
theorem summable (K B M : ℕ) : Summable (term K B M) := by sorry
theorem linear (p : Conditions n s h K B) (hm : m ≤ M*n) (ht : h ≤ t) :
    ((changes m n t s).card:ℝ) / (n:ℝ)^m ≤
      constant K B M * (((s-t:ℕ):ℝ) / n) := by sorry
end Continuity

namespace Threshold
open Shield WordModel
variable {ρ η : ℝ}
theorem critical (hρ : 0 < ρ) (hρ' : ρ < 1) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n m t : ℕ, n₀ ≤ n →
      |(t:ℝ)/n - ρ| ≤ δ →
      ((m:ℝ)/n ≤ 3*ρ/2 + δ →
        (possible m n (t+1):ℝ) ≤ (common m n t:ℝ) + (n:ℝ)^m*η) ∧
      ((m:ℝ)/n ≤ 2*ρ + δ →
        (possible m n (t+1):ℝ) ≤ (count m n t:ℝ) + (n:ℝ)^m*η) := by sorry
theorem below (hη : 0 < η) {n m t : ℕ} (hn : 0 < n)
    (ht : |(t:ℝ)/n - ρ| ≤ η/2) :
    ((m:ℝ)/n ≤ 3*ρ/2 - η →
      ∀ a : Fin m → Fin n, SomeLong (t+1) a → Every t a) ∧
    ((m:ℝ)/n ≤ 2*ρ - η →
      ∀ a : Fin m → Fin n, SomeLong (t+1) a → Success t a) := by sorry
theorem above (hρ : 0 < ρ) (hρ' : ρ < 1) (hη : 0 < η) (M : ℕ) :
    ∃ ξ c : ℝ, 0 < ξ ∧ 0 < c ∧ ∃ N : ℕ, ∀ n m t : ℕ, N ≤ n → m ≤ M*n →
    |(t:ℝ)/n - ρ| ≤ ξ →
      (3*ρ/2+η ≤ (m:ℝ)/n →
        (common m n t:ℝ)+(n:ℝ)^m*c ≤ count m n (t+1)) ∧
      (2*ρ+η ≤ (m:ℝ)/n →
        (count m n t:ℝ)+(n:ℝ)^m*c ≤ possible m n (t+1)) := by sorry
end Threshold
