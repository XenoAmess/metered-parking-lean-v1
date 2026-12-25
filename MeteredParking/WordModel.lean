module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace WordModel

variable {m n s t : ℕ} {a : Fin m → Fin n}

def Trace (t : ℕ) (a : Fin m → Fin n) (y : Fin m → ℕ) : Prop :=
  (∀ i, (a i).val ≤ y i) ∧
  (∀ i j : Fin m, i.val < j.val → j.val ≤ i.val + t → y i ≠ y j) ∧
  (∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
    ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z)

def Success (t : ℕ) (a : Fin m → Fin n) : Prop :=
  ∃ y : Fin m → ℕ, (∀ i, (a i).val ≤ y i ∧ y i < n) ∧
  (∀ i j : Fin m, i.val < j.val → j.val ≤ i.val + t → y i ≠ y j) ∧
  (∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
    ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z)

noncomputable def count (m n t : ℕ) : ℕ :=
  Nat.card {a : Fin m → Fin n // Success t a}

theorem success_iff : Success t a ↔ ∃ y, Trace t a y ∧ ∀ i, y i < n := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, ⟨fun i => (hy i).1, h⟩, fun i => (hy i).2⟩
  · rintro ⟨y, ⟨hy, h⟩, hn⟩
    exact ⟨y, fun i => ⟨hy i, hn i⟩, h⟩

private def AtStep (t : ℕ) (a : Fin m → Fin n) (y : Fin m → ℕ) (i : Fin m) : Prop :=
  (a i).val ≤ y i ∧
  (∀ j : Fin m, j.val < i.val → i.val ≤ j.val + t → y j ≠ y i) ∧
  (∀ z : ℕ, (a i).val ≤ z → z < y i →
    ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z)

private theorem init_trace (t : ℕ) (a : Fin m → Fin n) (k : ℕ) :
    ∃ y : Fin m → ℕ, ∀ i, i.val < k → AtStep t a y i := by
  classical
  induction k with
  | zero => exact ⟨fun _ => 0, fun i hi => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    by_cases hk : k < m
    · let c : Fin m := ⟨k, hk⟩
      let free (z : ℕ) := (a c).val ≤ z ∧
        ∀ j : Fin m, j.val < k → k ≤ j.val + t → y j ≠ z
      have avail : ∃ z, free z := by
        refine ⟨n + Finset.univ.sup y, ?_, ?_⟩
        · have := (a c).isLt
          omega
        · intro j _ _
          have hj : y j ≤ Finset.univ.sup y := Finset.le_sup (Finset.mem_univ j)
          have := (a c).isLt
          omega
      let z := Nat.find avail
      let w (i : Fin m) := if i.val < k then y i else z
      have prev (j : Fin m) (hj : j.val < k) : w j = y j := ite_eq_left hj
      refine ⟨w, ?_⟩
      intro i hi
      by_cases h : i.val < k
      · obtain ⟨hl, hu, hs⟩ := hy i h
        unfold AtStep
        rw [prev i h]
        refine ⟨hl, ?_, ?_⟩
        · intro j hj hjt
          rw [prev j (by omega)]
          exact hu j hj hjt
        · intro x hx hxi
          obtain ⟨j, hj, hjt, he⟩ := hs x hx hxi
          exact ⟨j, hj, hjt, (prev j (by omega)).trans he⟩
      · have hic : i = c := Fin.ext (show i.val = k by omega)
        subst i
        have hcz : w c = z := ite_eq_right h
        unfold AtStep
        rw [hcz]
        have hz : free z := Nat.find_spec avail
        refine ⟨hz.1, ?_, ?_⟩
        · intro j hj hjt
          rw [prev j hj]
          exact hz.2 j hj hjt
        · intro x hx hxi
          by_contra hnone
          apply Nat.find_min avail hxi
          refine ⟨hx, ?_⟩
          intro j hj hjt heq
          exact hnone ⟨j, hj, hjt, (prev j hj).trans heq⟩
    · exact ⟨y, fun i _ => hy i (by omega)⟩

private theorem prefix_eq {y z : Fin m → ℕ} (hy : Trace t a y) (hz : Trace s a z)
    (same : ∀ j i : Fin m, j.val < i.val → (i.val ≤ j.val + t ↔ i.val ≤ j.val + s)) :
    y = z := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_trichotomy (y i) (z i) with h | h | h
    · obtain ⟨j, hj, hjt, he⟩ := hz.2.2 i _ (hy.1 i) h
      exact False.elim (hy.2.1 j i hj ((same j i hj).mpr hjt) ((ih j hj).trans he))
    · exact h
    · obtain ⟨j, hj, hjt, he⟩ := hy.2.2 i _ (hz.1 i) h
      exact False.elim (hz.2.1 j i hj ((same j i hj).mp hjt) ((ih j hj).symm.trans he))

theorem existsUnique_trace (t : ℕ) (a : Fin m → Fin n) : ∃! y, Trace t a y := by
  obtain ⟨y, hy⟩ := init_trace t a m
  have H : Trace t a y :=
    ⟨fun i => (hy i i.isLt).1, fun j i => (hy i i.isLt).2.1 j, fun i => (hy i i.isLt).2.2⟩
  exact ⟨y, H, fun _ h => prefix_eq h H (fun _ _ _ => Iff.rfl)⟩

/-- Until the first release under the longer meter, every position reached under the
short meter has already been used under the longer one, possibly by an earlier car. -/
theorem early_image {y z : Fin m → ℕ} (hy : Trace t a y) (hz : Trace s a z)
    (i : Fin m) (hi : i.val ≤ s) : ∃ j : Fin m, j.val ≤ i.val ∧ z j = y i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_trichotomy (y i) (z i) with h | h | h
    · obtain ⟨j, hj, _, he⟩ := hz.2.2 i _ (hy.1 i) h
      exact ⟨j, hj.le, he⟩
    · exact ⟨i, le_rfl, h.symm⟩
    · obtain ⟨j, hj, _, he⟩ := hy.2.2 i _ (hz.1 i) h
      obtain ⟨k, hk, ek⟩ := ih j hj (by omega)
      exact False.elim (hz.2.1 k i (by omega) (by omega) (ek.trans he))

theorem success_of_short (h : m ≤ s + 1) (ha : Success s a) : Success t a := by
  obtain ⟨z, hz, hn⟩ := success_iff.mp ha
  obtain ⟨y, hy, _⟩ := existsUnique_trace t a
  refine success_iff.mpr ⟨y, hy, ?_⟩
  intro i
  obtain ⟨j, _, he⟩ := early_image hy hz i (by omega)
  exact he ▸ hn j

theorem count_short (h : m ≤ s + 1) : count m n s ≤ count m n t := by
  let f : {a : Fin m → Fin n // Success s a} → {a : Fin m → Fin n // Success t a} :=
    fun x => ⟨x.val, success_of_short h x.property⟩
  exact Nat.card_le_card_of_injective f fun _ _ e => Subtype.ext (congrArg (fun v : {a : Fin m → Fin n // Success t a} => v.val) e)

theorem count_initial (h : m ≤ s + 1) (g : m ≤ t + 1) :
    count m n s = count m n t :=
  le_antisymm (count_short h) (count_short g)

/-- No single search crosses more than the number of cars still active. -/
theorem displacement {y : Fin m → ℕ} (hy : Trace t a y) (i : Fin m) :
    y i ≤ (a i).val + t := by
  let A := Finset.univ.filter (fun j : Fin m => j.val < i.val ∧ i.val ≤ j.val + t)
  have hc : A.card ≤ t := by
    have ho : A.card ≤ (Finset.range t).card := by
      apply Finset.card_le_card_of_injOn (fun j => i.val - j.val - 1)
      · intro j hj
        obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by dsimp; omega)
      · intro j hj k hk he
        obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hj).2
        obtain ⟨h₃,h₄⟩ := (Finset.mem_filter.mp hk).2
        exact Fin.ext (by dsimp at he; omega)
    simpa using ho
  have hsub : Finset.range (y i - (a i).val) ⊆ A.image (fun j => y j - (a i).val) := by
    intro d hd
    have hlt := Finset.mem_range.mp hd
    obtain ⟨j, hj, hg, je⟩ := hy.2.2 i ((a i).val + d) (by omega) (by omega)
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hg⟩, ?_⟩
    omega
  have hc' := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hc)
  rw [Finset.card_range] at hc'
  omega

theorem success_of_low (h : ∀ i, (a i).val + t < n) : Success t a := by
  obtain ⟨y, hy, _⟩ := existsUnique_trace t a
  exact success_iff.mpr ⟨y, hy, fun i => lt_of_le_of_lt (displacement hy i) (h i)⟩

theorem first_capacity (h : Success s a) (k b : ℕ) (hk : k ≤ m) (hs : k ≤ s+1)
    (hb : ∀ i : Fin m, i.val < k → b ≤ (a i).val) : k ≤ n - b := by
  obtain ⟨y, hy, hn⟩ := success_iff.mp h
  let ι : Fin k → Fin m := fun i => ⟨i.val, by omega⟩
  have hl (i : Fin k) : b ≤ y (ι i) :=
    (hb _ i.isLt).trans (hy.1 _)
  let f : Fin k → Fin (n-b) := fun i =>
    ⟨y (ι i) - b, by have hj := hn (ι i); have := hl i; omega⟩
  have hin : Function.Injective f := by
    intro i j he
    have hv : y (ι i) - b = y (ι j) - b := congrArg Fin.val he
    have yi := hl i
    have yj := hl j
    have eq : y (ι i) = y (ι j) := by omega
    rcases lt_trichotomy i.val j.val with lt | e | gt
    · exact False.elim (hy.2.1 (ι i) (ι j) lt (by dsimp [ι]; omega) eq)
    · exact Fin.ext e
    · exact False.elim (hy.2.1 (ι j) (ι i) gt (by dsimp [ι]; omega) eq.symm)
  simpa using Fintype.card_le_of_injective f hin

theorem constant_witness (ht : t < n) (hs : t < s) (hm : t+2 ≤ m) :
    ∃ a : Fin m → Fin n, (∀ i, (a i).val = n-t-1) ∧ Success t a ∧ ¬ Success s a := by
  let word : Fin m → Fin n := fun _ => ⟨n-t-1, by omega⟩
  refine ⟨word, fun _ => rfl, success_of_low ?_, ?_⟩
  · intro i
    dsimp [word]
    omega
  · intro h
    have := first_capacity h (t+2) (n-t-1) hm (by omega) (fun _ _ => le_refl _)
    omega

theorem count_strict_short (hm : m ≤ s + 1) (ht : t < n) (hl : t+2 ≤ m) :
    count m n s < count m n t := by
  classical
  let f : {a : Fin m → Fin n // Success s a} → {a : Fin m → Fin n // Success t a} :=
    fun x => ⟨x.val, success_of_short hm x.property⟩
  have inj : Function.Injective f := by
    intro x y e
    have e' := congrArg (fun v : {a : Fin m → Fin n // Success t a} => v.val) e
    exact Subtype.ext e'
  obtain ⟨w, _, hwt, hws⟩ := constant_witness ht (s:=s) (by omega) hl
  unfold count
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_of_notMem f inj (b := ⟨w, hwt⟩)
  rintro ⟨v, hv⟩
  have hv' : v.val = w := congrArg (fun u : {a : Fin m → Fin n // Success t a} => u.val) hv
  exact hws (hv' ▸ v.property)

theorem impossible (hn : n ≤ s) (hm : n < m) : ¬ Success s a := by
  intro h
  have := first_capacity h (n+1) 0 (by omega) (by omega) (fun _ _ => Nat.zero_le _)
  omega

theorem count_zero (hn : n ≤ s) (hm : n < m) : count m n s = 0 := by
  have : IsEmpty {a : Fin m → Fin n // Success s a} :=
    ⟨fun v => impossible hn hm v.property⟩
  exact Nat.card_of_isEmpty

theorem strict_short_iff (hm : m ≤ s + 1) :
    count m n s < count m n t ↔ t < n ∧ t+2 ≤ m := by
  refine ⟨fun lt => ?_, fun h => count_strict_short hm h.1 h.2⟩
  have h₁ : t+2 ≤ m := by
    by_contra h
    exact lt.ne (count_initial hm (by omega))
  refine ⟨?_, h₁⟩
  by_contra h
  rw [count_zero (s:=t) (by omega) (by omega)] at lt
  omega

/-- For any pair with the longer meter at or above the street size,
the only plateau is before the first release or after both counts vanish. -/
theorem comparison_full (ht : t < s) (hn : n ≤ s) :
    count m n s ≤ count m n t ∧
    (count m n s < count m n t ↔ t < n ∧ t+2 ≤ m) := by
  by_cases hm : m ≤ s + 1
  · exact ⟨count_short hm, strict_short_iff hm⟩
  have hl : n < m := by omega
  rw [count_zero hn hl]
  refine ⟨Nat.zero_le _, ?_⟩
  constructor
  · intro lt
    by_cases h : t < n
    · exact ⟨h, by omega⟩
    · rw [count_zero (s:=t) (by omega) hl] at lt
      omega
  · rintro ⟨h, g⟩
    obtain ⟨a, _, ha, _⟩ := constant_witness h ht g
    have : Nonempty {a : Fin m → Fin n // Success t a} := ⟨⟨a, ha⟩⟩
    exact Nat.card_pos

theorem comparison_zero (hs : 0 < s) :
    count m n s ≤ count m n 0 ∧
    (count m n s < count m n 0 ↔ 0 < n ∧ 2 ≤ m) := by
  classical
  by_cases h : m ≤ s + 1
  · exact ⟨count_short h, strict_short_iff h⟩
  by_cases hn : n ≤ s
  · exact comparison_full hs hn
  have hp : 0 < n := by omega
  have hm : 0+2 ≤ m := by omega
  let f : {a : Fin m → Fin n // Success s a} → {a : Fin m → Fin n // Success 0 a} :=
    fun x => ⟨x.val, success_of_low (fun i => (x.val i).isLt)⟩
  have inj : Function.Injective f := by
    intro x y e
    have e' := congrArg (fun v : {a : Fin m → Fin n // Success 0 a} => v.val) e
    exact Subtype.ext e'
  obtain ⟨w, _, hwt, hws⟩ := constant_witness hp hs hm
  have lt : count m n s < count m n 0 := by
    unfold count
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_of_notMem f inj (b := ⟨w, hwt⟩)
    rintro ⟨v, hv⟩
    have hv' : v.val = w := congrArg (fun u : {a : Fin m → Fin n // Success 0 a} => u.val) hv
    exact hws (hv' ▸ v.property)
  exact ⟨lt.le, fun _ => ⟨hp, hm⟩, fun _ => lt⟩

end WordModel
