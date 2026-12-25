module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Flux
open Finset

variable {m n : ℕ}

def window (t : ℕ) (j : Fin m) : Finset (Fin m) :=
  univ.filter fun i => i.val ≤ j.val ∧ j.val ≤ i.val + t

def flow (a : Fin m → Fin n) (y : Fin m → ℕ) (t : ℕ) (j : Fin m) (x : ℕ) :=
  (window t j).filter fun i => (a i).val < x ∧ x ≤ y i

def demand (a : Fin m → Fin n) (S : Finset (Fin m)) (l x : ℕ) :=
  S.filter fun i => l ≤ (a i).val ∧ (a i).val < x

def bucket (f : Fin m → ℕ) (b : ℕ) := univ.filter fun i => f i = b

def scale (K : ℕ) := 2 * (K+2) * 3^K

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
    (flow a y t i (a i).val).card + (demand a (window t i) (a i).val x).card := by
  let occ := (window t i).filter fun j => (a i).val ≤ y j ∧ y j < x
  have sub : Ico (a i).val x ⊆ occ.image y := by
    intro z hz
    obtain ⟨hl,hu⟩ := mem_Ico.mp hz
    obtain ⟨j,hji,ht,rfl⟩ := first i z hl (lt_of_lt_of_le hu hx)
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, hji.le, ht⟩, hl, hu⟩, rfl⟩
  have hc := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ico] at hc
  have dis : Disjoint (flow a y t i x) occ := by
    apply disjoint_left.mpr
    intro j hj hk
    exact (not_lt.mpr (mem_filter.mp hj).2.2) (mem_filter.mp hk).2.2
  have h : flow a y t i x ∪ occ ⊆
      flow a y t i (a i).val ∪ demand a (window t i) (a i).val x := by
    intro j hj
    have hr := right j
    simp only [mem_union, flow, occ, demand, mem_filter] at hj ⊢
    rcases hj with ⟨hw,h1,h2⟩ | ⟨hw,h1,h2⟩
    · by_cases hv : (a j).val < (a i).val
      · exact Or.inl ⟨hw,hv,by have := right i; omega⟩
      · exact Or.inr ⟨hw,by omega,h1⟩
    · by_cases hv : (a j).val < (a i).val
      · exact Or.inl ⟨hw,hv,h1⟩
      · exact Or.inr ⟨hw,by omega,by omega⟩
  have hh := (card_le_card h).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis] at hh
  exact (Nat.add_le_add_left hc _).trans hh

def recent (S : Finset (Fin m)) (f : Fin m → ℕ) (b k : ℕ) :=
  S.filter fun i => b < f i + k

def layer (S : Finset (Fin m)) (f : Fin m → ℕ) (b k : ℕ) :=
  S.filter fun i => b = f i + k

lemma recent_step (S : Finset (Fin m)) (f : Fin m → ℕ) (b k : ℕ) :
    (recent S f b (k+1)).card ≤ (recent S f b k).card + (layer S f b k).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  simp only [recent, layer, mem_union, mem_filter] at hi ⊢
  rcases hi with ⟨hs,h⟩
  by_cases he : b = f i + k
  · exact Or.inr ⟨hs,he⟩
  · exact Or.inl ⟨hs,by omega⟩

lemma recent_zero {S : Finset (Fin m)} {b : ℕ} (hb : ∀ i ∈ S, f i ≤ b) :
    recent S f b 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hs,h⟩ := mem_filter.mp hi
  exact (not_lt.mpr (hb i hs)) h

lemma recent_full {S : Finset (Fin m)} {b : ℕ} (hb : ∀ i ∈ S, b < f i + K) :
    recent S f b K = S := filter_true_of_mem hb

def Span (f : Fin m → ℕ) (t K : ℕ) : Prop :=
  Monotone f ∧ ∀ (i j : Fin m), i.val ≤ j.val → j.val ≤ i.val + t → f j < f i + K

lemma span_blocks {h : ℕ} (hh : 0 < h) (ht : t+h ≤ K*h) :
    Span (fun i : Fin m => i.val / h) t K := by
  refine ⟨fun i j he => Nat.div_le_div_right he, ?_⟩
  intro i j _ hj
  apply (Nat.div_lt_iff_lt_mul hh).mpr
  rw [Nat.add_mul, Nat.mul_comm (i.val / h)]
  have h1 := Nat.mod_add_div i.val h
  have h2 := Nat.mod_lt i.val hh
  omega

lemma window_demand (good : Good a f K) (sp : Span f t K)
    (i : Fin m) {l x : ℕ} (hl : l < x) (hx : x ≤ n) :
    scale K * (K+2) * (demand a (window t i) l x).card ≤
      K * (scale K * (x-l) + (n-x)) := by
  let S := demand a (window t i) l x
  have hb (j) (hj : j ∈ S) : f j ≤ f i ∧ f i < f j + K := by
    obtain ⟨_, h1,h2⟩ := mem_filter.mp (mem_filter.mp hj).1
    exact ⟨sp.1 (show j ≤ i from h1),sp.2 j i h1 h2⟩
  suffices he : ∀ k : ℕ, scale K * (K+2) * (recent S f (f i) k).card ≤
      k * (scale K * (x-l) + (n-x)) by
    simpa only [recent_full (S := S) (b := f i) (K := K) (f := f)
      (fun j hj => (hb j hj).2)] using he K
  intro k
  induction k with
  | zero =>
    rw [recent_zero (fun j hj => (hb j hj).1)]
    simp
  | succ k ih =>
    have hs : layer S f (f i) k ⊆ demand a (bucket f (f i - k)) l x := by
      intro j hj
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,(mem_filter.mp hj).2⟩
    have h1 := (Nat.mul_le_mul_left (scale K * (K+2)) (card_le_card hs)).trans
      (good (f i-k) l x hl hx)
    have h2 := Nat.mul_le_mul_left (scale K * (K+2)) (recent_step S f (f i) k)
    rw [Nat.mul_add (scale K * (K+2))] at h2
    rw [Nat.succ_mul]
    exact h2.trans (Nat.add_le_add ih h1)

/-- The cost of one more age group, in integer arithmetic. -/
lemma arithmetic {A R L X Y Z D b c d : ℕ}
    (layerBound : A * (K+2) * b ≤ A*L + R)
    (windowBound : A * (K+2) * D ≤ K * (A*L + R))
    (budget : 2 * (K+2) * Z ≤ 2 * (K+2) * X + L)
    (cutBound : Y + L ≤ Z + D) (persist : X ≤ Y + d) (step : d ≤ c + b) :
    A*d + R ≤ 3 * (A*c + R) := by
  have au : 0 < K+2 := by omega
  have h : 3*A*L ≤ 2*K*R + 2*(K+2)*A*d := by
    linarith only [Nat.mul_le_mul_left A budget,
      Nat.mul_le_mul_left (2*(K+2)*A) cutBound,
      Nat.mul_le_mul_left (2*(K+2)*A) persist, windowBound]
  apply Nat.le_of_mul_le_mul_left _ au
  linarith only [h, layerBound, Nat.mul_le_mul_left ((K+2)*3*A) step, Nat.zero_le R]

lemma persist {i j : Fin m} {x k : ℕ} (sp : Span f t K)
    (hi : i ∈ layer (flow a y t j x) f (f j) k) :
    (flow a y t j x).card ≤ (flow a y t i x).card +
      (recent (flow a y t j x) f (f j) (k+1)).card := by
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have hij := (mem_filter.mp (mem_filter.mp hi).1).2.1
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro r hr
  apply mem_union.mpr
  by_cases hri : r ≤ i
  · obtain ⟨hw,hc⟩ := mem_filter.mp hr
    have ht := (mem_filter.mp hw).2.2
    exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,hri,le_trans hij ht⟩,hc⟩)
  · have hf := sp.1 (le_of_not_ge hri)
    exact Or.inr (mem_filter.mpr ⟨hr,by omega⟩)

lemma peak_bound (good : Good a f K) (sp : Span f t K)
    (right : ∀ i, (a i).val ≤ y i)
    (first : ∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
        ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z)
    (j : Fin m) {x : ℕ} (hx : x ≤ n)
    (peak : ∀ i : Fin m, 2 * (K+2) * (flow a y t i (a i).val).card + (a i).val ≤
      2 * (K+2) * (flow a y t j x).card + x) :
    2 * (K+2) * (flow a y t j x).card + x ≤ n := by
  let S := flow a y t j x
  have hb (i) (hi : i ∈ S) : f i ≤ f j ∧ f j < f i + K := by
    obtain ⟨_, h1,h2⟩ := mem_filter.mp (mem_filter.mp hi).1
    exact ⟨sp.1 (show i ≤ j from h1),sp.2 i j h1 h2⟩
  have bound (k : ℕ) : scale K * (recent S f (f j) k).card + (n-x) ≤ 3^k * (n-x) := by
    induction k with
    | zero =>
      rw [recent_zero (fun i hi => (hb i hi).1)]
      simp
    | succ k ih =>
      have st := recent_step S f (f j) k
      rw [pow_succ, Nat.mul_comm (3^k), Nat.mul_assoc]
      refine le_trans ?_ (Nat.mul_le_mul_left 3 ih)
      by_cases hn : (layer S f (f j) k).Nonempty
      · obtain ⟨i,hi,hmin⟩ := exists_min_image _ (fun i => (a i).val) hn
        have hxy := (mem_filter.mp (mem_filter.mp hi).1).2
        have hsub : layer S f (f j) k ⊆ demand a (bucket f (f j - k)) (a i).val x := by
          intro r hr
          have he := (mem_filter.mp hr).2
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,
            hmin r hr,(mem_filter.mp (mem_filter.mp hr).1).2.1⟩
        have bd := (Nat.mul_le_mul_left (scale K * (K+2)) (card_le_card hsub)).trans
          (good (f j - k) _ _ hxy.1 hx)
        have mx := peak i
        exact arithmetic bd (window_demand good sp i hxy.1 hx)
          (by omega) (cut right first hxy.1 hxy.2) (persist sp hi) st
      · simp only [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.add_zero] at st
        have hs := Nat.mul_le_mul_left (scale K) st
        omega
  have h := bound K
  rw [recent_full (fun i hi => (hb i hi).2)] at h
  unfold scale at h
  rw [Nat.mul_comm (2 * (K+2)),Nat.mul_assoc] at h
  have hf := Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) h)
    (by positivity : 0 < 3^K)
  change 2 * (K+2) * S.card + x ≤ n
  omega

/-- For every cut, all cars still present just after insertion and before release. -/
theorem envelope (good : Good a f K) (sp : Span f t K)
    (right : ∀ i, (a i).val ≤ y i)
    (first : ∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
        ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z)
    (j : Fin m) (x : ℕ) (hx : x ≤ n) :
    2 * (K+2) * (flow a y t j x).card + x ≤ n := by
  let weight (i : Fin m) := 2 * (K+2) * (flow a y t i (a i).val).card + (a i).val
  obtain ⟨i,_,hi⟩ := exists_max_image univ weight ⟨j,mem_univ _⟩
  by_cases h : weight i ≤ 2 * (K+2) * (flow a y t j x).card + x
  · exact peak_bound good sp right first j hx (fun r => (hi r (mem_univ _)).trans h)
  · exact (le_of_not_ge h).trans (peak_bound good sp right first i (a i).isLt.le
      (fun r => hi r (mem_univ _)))

theorem safe (good : Good a f K) (sp : Span f t K)
    (right : ∀ i, (a i).val ≤ y i)
    (first : ∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
        ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z) :
    ∀ i, y i < n := by
  intro i
  by_contra! hn
  have h := envelope good sp right first i n (le_refl n)
  have hpos : 0 < (flow a y t i n).card := card_pos.mpr ⟨i, mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _, le_rfl, by omega⟩,(a i).isLt,hn⟩⟩
  have hp := Nat.mul_pos (show 0 < 2*(K+2) by omega) hpos
  omega

end Flux
