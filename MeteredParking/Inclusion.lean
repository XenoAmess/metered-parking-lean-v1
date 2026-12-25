module

public import MeteredParking.WordModel
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
Sufficient containment range from the public note of Agent 34,
"Exact containment and intersection of metered parking functions".
The two regimes can use the same tail comparison after a choice of
the first index retained in the cumulative counts.
-/

namespace Inclusion
open WordModel Finset

variable {m n t s k : ℕ} {a : Fin m → Fin n} {y z : Fin m → ℕ}

private lemma early_le (hy : Trace t a y) (hz : Trace s a z) (i : Fin m) (hi : i.val ≤ s) :
    y i ≤ z i := by
  by_contra! h
  obtain ⟨j,hj,_,he⟩ := hy.2.2 i _ (hz.1 i) h
  obtain ⟨r,hr,er⟩ := early_image hy hz j (by omega)
  exact hz.2.1 r i (by omega) (by omega) (er.trans he)

private def tailAt (S : Finset (Fin m)) (w : Fin m → ℕ) (h : ℕ) :=
  #{j ∈ S | h ≤ w j}

private def stripe (S : Finset (Fin m)) (w : Fin m → ℕ) (l h : ℕ) :=
  S.filter fun j => l ≤ w j ∧ w j < h

private lemma tail_split (S : Finset (Fin m)) (w : Fin m → ℕ) {l h : ℕ} (hl : l < h) :
    tailAt S w h + (stripe S w l h).card = tailAt S w l := by
  have hs := card_filter_add_card_filter_not (s := S.filter fun j => l ≤ w j)
    (fun j => h ≤ w j)
  have eq : (S.filter fun j => l ≤ w j).filter (fun j => h ≤ w j) =
      S.filter (fun j => h ≤ w j) := by
    ext j
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hl.le.trans h.2⟩,h.2⟩⟩
  rw [eq] at hs
  simpa only [filter_filter,not_le,tailAt,stripe] using hs

private lemma stripe_split (S : Finset (Fin m)) (w : Fin m → ℕ)
    (l h : ℕ) (p : Fin m → Prop) [DecidablePred p] :
    (stripe (S.filter p) w l h).card +
      (stripe (S.filter fun j => ¬ p j) w l h).card = (stripe S w l h).card := by
  simpa only [stripe,filter_filter,and_comm] using
    card_filter_add_card_filter_not (s := stripe S w l h) p

/-- Every position in [z i,h) is blocked on the left. The right side
has distinct positions and lacks z i until insertion. -/
private lemma room (hy : Trace t a y) (hz : Trace s a z)
    {i : Fin m} {h : ℕ} (l : z i < h) (u : h ≤ y i)
    {T : Finset (Fin m)}
    (cover : ∀ j : Fin m, j.val < i.val → i.val ≤ j.val + t → j ∈ T)
    (live : ∀ j ∈ T, j.val < i.val ∧ i.val ≤ j.val + s) :
    (stripe T z (z i) h).card < (stripe T y (z i) h).card := by
  have left : Ico (z i) h ⊆ (stripe T y (z i) h).image y := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
    obtain ⟨j,hj,ht,he⟩ := hy.2.2 i x ((hz.1 i).trans h₁) (h₂.trans_le u)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨cover j hj ht,by omega⟩,he⟩
  have hl := (card_le_card left).trans card_image_le
  have hr : (stripe T z (z i) h).card ≤ (Ico (z i + 1) h).card := by
    apply card_le_card_of_injOn z
    · intro j hj
      obtain ⟨hj,h₁,h₂⟩ := mem_filter.mp hj
      obtain ⟨hji,hjs⟩ := live j hj
      have ne := hz.2.1 j i hji hjs
      exact mem_Ico.mpr ⟨by omega,h₂⟩
    · intro j hj r hr he
      obtain ⟨hji,hjs⟩ := live j (mem_filter.mp hj).1
      obtain ⟨hri,hrs⟩ := live r (mem_filter.mp hr).1
      rcases lt_trichotomy j.val r.val with e|e|e
      · exact False.elim (hz.2.1 j r e (by omega) he)
      · exact Fin.ext e
      · exact False.elim (hz.2.1 r j e (by omega) he.symm)
  rw [Nat.card_Ico] at hl hr
  omega

private def indices (m k r : ℕ) :=
  univ.filter fun j : Fin m => k ≤ j.val ∧ j.val < r

/-- Positions already released by the longer meter occur on both sides
with equal multiplicity. They do not affect the strict slack in a stripe. -/
private lemma slack (hy : Trace t a y) (hz : Trace s a z) (ht : t < s)
    (base : k ≤ s+1-t) (early : k = 0 → m ≤ s+t+2) (late : k ≠ 0 → m ≤ s+k+1)
    {i : Fin m} {h : ℕ} (l : z i < h) (u : h ≤ y i)
    (ih : ∀ b, tailAt (indices m k i.val) y b ≤ tailAt (indices m k i.val) z b) :
    tailAt (indices m k i.val) y h < tailAt (indices m k i.val) z h := by
  have started : s < i.val := by
    by_contra! e
    have := early_le hy hz i e
    omega
  let S := indices m k i.val
  let p (j : Fin m) := i.val ≤ j.val + s
  let T := S.filter p
  let U := S.filter fun j => ¬ p j
  have cover (j : Fin m) (hj : j.val < i.val) (htj : i.val ≤ j.val + t) : j ∈ T := by
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,hj⟩,show i.val ≤ j.val + s by omega⟩
  have live (j : Fin m) (hj : j ∈ T) : j.val < i.val ∧ i.val ≤ j.val + s :=
    ⟨(mem_filter.mp (mem_filter.mp hj).1).2.2,(mem_filter.mp hj).2⟩
  have eq : stripe U y (z i) h = stripe U z (z i) h := by
    refine filter_congr fun j hj => ?_
    have h₁ := (mem_filter.mp (mem_filter.mp hj).1).2.1
    have h₂ : ¬ i.val ≤ j.val + s := (mem_filter.mp hj).2
    have hjt : j.val ≤ t := by
      by_cases hk : k = 0
      · have := early hk
        omega
      · have := late hk
        omega
    have e := le_antisymm (early_le hy hz j (by omega)) (early_le hz hy j hjt)
    rw [e]
  have gy : (stripe T y (z i) h).card + (stripe U y (z i) h).card =
      (stripe S y (z i) h).card := stripe_split S y _ _ p
  have gz : (stripe T z (z i) h).card + (stripe U z (z i) h).card =
      (stripe S z (z i) h).card := stripe_split S z _ _ p
  rw [eq] at gy
  have margin := room hy hz l u cover live
  have ly := tail_split S y l
  have lz := tail_split S z l
  have old : tailAt S y (z i) ≤ tailAt S z (z i) := ih _
  change tailAt S y h < tailAt S z h
  omega


private lemma append (w : Fin m → ℕ) (i : Fin m) (h : ℕ) :
    tailAt (indices m k (i.val+1)) w h =
      tailAt (indices m k i.val) w h + if k ≤ i.val ∧ h ≤ w i then 1 else 0 := by
  by_cases hk : k ≤ i.val
  · have e : indices m k (i.val+1) = insert i (indices m k i.val) := by
      ext j
      simp only [indices,mem_filter,mem_univ,true_and,mem_insert]
      omega
    have ne : i ∉ (indices m k i.val).filter (fun j => h ≤ w j) := by simp [indices]
    rw [e]
    unfold tailAt
    rw [filter_insert]
    by_cases he : h ≤ w i <;> simp [he,hk,card_insert_of_notMem ne]
  · have e : indices m k (i.val+1) = indices m k i.val := by
      ext j
      simp only [indices,mem_filter,mem_univ,true_and]
      omega
    simp [e,hk]

private lemma tails (hy : Trace t a y) (hz : Trace s a z) (ht : t < s)
    (base : k ≤ s+1-t) (early : k = 0 → m ≤ s+t+2) (late : k ≠ 0 → m ≤ s+k+1)
    (r : ℕ) (hr : r ≤ m) :
    ∀ h, tailAt (indices m k r) y h ≤ tailAt (indices m k r) z h := by
  induction r with
  | zero => simp [tailAt,indices]
  | succ r ih =>
    intro h
    let i : Fin m := ⟨r,hr⟩
    specialize ih (by omega)
    have orig := ih h
    rw [append y i,append z i]
    by_cases pos : k ≤ i.val ∧ h ≤ y i
    · rw [ite_eq_left pos]
      by_cases hi : h ≤ z i
      · rw [ite_eq_left (And.intro pos.1 hi)]
        exact Nat.add_le_add_right orig _
      · exact (slack hy hz ht base early late (lt_of_not_ge hi) pos.2 ih).trans_le
          (Nat.le_add_right _ _)
    · rw [ite_eq_right pos,Nat.add_zero]
      exact orig.trans (Nat.le_add_right _ _)

/-- The common sufficient range for reverse containment from Agent 34.
The left endpoint k is zero in the first regime, and the number of
long-meter departures before the final search in the second. -/
theorem short {m n t s : ℕ} {a : Fin m → Fin n}
    (ht : t < s) (hm : m ≤ s+2+max t (s-t)) (h : Success s a) : Success t a := by
  obtain ⟨z,hz,hn⟩ := success_iff.mp h
  obtain ⟨y,hy,_⟩ := existsUnique_trace t a
  let k := if m ≤ s+t+2 then 0 else m-s-1
  have base : k ≤ s+1-t := by unfold k; split <;> omega
  have early : k = 0 → m ≤ s+t+2 := by unfold k; split <;> omega
  have late : k ≠ 0 → m ≤ s+k+1 := by unfold k; split <;> omega
  have bound := tails hy hz ht base early late m le_rfl n
  have e : tailAt (indices m k m) z n = 0 := by
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun i hi =>
      (not_le.mpr (hn i)) (mem_filter.mp hi).2)
  rw [e] at bound
  refine success_iff.mpr ⟨y,hy,?_⟩
  intro i
  by_cases hi : i.val < k
  · exact (early_le hy hz i (by omega)).trans_lt (hn i)
  by_contra! bad
  have pos : 0 < tailAt (indices m k m) y n :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,i.isLt⟩,bad⟩⟩
  omega

end Inclusion
