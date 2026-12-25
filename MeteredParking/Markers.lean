module

public import MeteredParking.Shield

@[expose] public section

namespace Markers
open WordModel Shield

/-- Count successes lost when the common meter is reduced from s to q. -/
noncomputable def gap (m n q s : ℕ) :=
  Nat.card {a : Fin m → Fin n // Success s a ∧ ¬ Success q a}

variable {m N q s d t : ℕ}

private structure Four (m : ℕ) where
  a : Fin m
  b : Fin m
  c : Fin m
  e : Fin m

private def mark (x : Four m) (i : Fin m) : Prop :=
  i = x.a ∨ i = x.b ∨ i = x.c ∨ i = x.e

private instance (x : Four m) (i : Fin m) : Decidable (mark x i) := by
  unfold mark
  infer_instance

private def put (x : Four m) (w : Fin m → Fin N) (i : Fin m) : Fin (N+2) :=
  if i = x.e then ⟨N+1, by omega⟩
  else if mark x i then ⟨N, by omega⟩ else ⟨(w i).val, by omega⟩

private lemma put_low {x : Four m} {i : Fin m} (w : Fin m → Fin N) (h : ¬ mark x i) :
    (put x w i).val = (w i).val := by
  have he : i ≠ x.e := fun e => h (Or.inr (Or.inr (Or.inr e)))
  simp [put, he, h]

private lemma put_high (x : Four m) (w : Fin m → Fin N) (i : Fin m) :
    N ≤ (put x w i).val ↔ mark x i := by
  by_cases h : mark x i
  · simp only [put, ite_eq_left h]
    split <;> simp [h]
  · rw [put_low w h]
    simp [h]

/-- Clipping the unmarked outcomes leaves all their lower blocking witnesses
in place. Marked indices can be restored as unmoved background letters. -/
private lemma isolate {x : Four m} {w : Fin m → Fin N} {y : Fin m → ℕ}
    {a : Fin m → Fin (N+2)} (hw : Safe s w) (ht : t ≤ s) (hy : Trace t a y)
    (low : ∀ i, ¬ mark x i → (a i).val = (w i).val)
    (high : ∀ i, N ≤ (a i).val ↔ mark x i) :
    ∀ i, N ≤ y i → mark x i := by
  let v (i : Fin m) := if mark x i then (w i).val else min (y i) N
  have bound : ∀ i, v i < N := by
    apply hw v
    · intro i
      by_cases hi : mark x i
      · simp [v, hi]
      · have h := hy.1 i
        rw [low i hi] at h
        simpa only [v, ite_eq_right hi, le_min_iff] using And.intro h (w i).isLt.le
    · intro i z hz hv
      by_cases hi : mark x i
      · simp only [v, ite_eq_left hi] at hv
        omega
      simp only [v, ite_eq_right hi, lt_min_iff] at hv
      obtain ⟨j,hji,htj,hj⟩ := hy.2.2 i z (by rwa [low i hi]) hv.1
      have hj' : ¬ mark x j := by
        intro e
        have h := ((high j).mpr e).trans (hy.1 j)
        omega
      exact ⟨j,hji,by omega,by simp [v,hj',hj,min_eq_left hv.2.le]⟩
  intro i hi
  by_contra he
  have h := bound i
  simp [v, he, min_eq_right hi] at h

private lemma separate {x : Four m} {w : Fin m → Fin N} {y : Fin m → ℕ}
    (hw : Safe s w) (ht : t ≤ s) (hy : Trace t (put x w) y) :
    ∀ i, N ≤ y i → mark x i :=
  isolate hw ht hy (fun _ => put_low w) (put_high x w)

private lemma stop {x : Four m} {w : Fin m → Fin N} {y : Fin m → ℕ}
    (hw : Safe s w) (ht : t ≤ s) (hy : Trace t (put x w) y)
    (i : Fin m) (z : ℕ) (hz : N ≤ z) (hp : (put x w i).val ≤ z)
    (free : ∀ j, mark x j → j.val < i.val → i.val ≤ j.val + t → y j ≠ z) :
    y i ≤ z := by
  by_contra! h
  obtain ⟨j,hji,htj,hj⟩ := hy.2.2 i z hp h
  exact free j (separate hw ht hy j (by omega)) hji htj hj

private structure Timing (x : Four m) (q s : ℕ) : Prop where
  ab : x.a.val + q < x.b.val
  bc : x.b.val < x.c.val
  ce : x.c.val < x.e.val
  ab' : x.b.val ≤ x.a.val + s
  bc' : x.c.val ≤ x.b.val + q
  ce' : x.e.val ≤ x.c.val + q
  ac : x.a.val + s < x.c.val
  be : x.b.val + s < x.e.val

private lemma first_rows {x : Four m} {w : Fin m → Fin N}
    (hw : Safe s w) (hx : Timing x q s) :
    (∀ y, Trace s (put x w) y →
      y x.a = N ∧ y x.b = N+1 ∧ y x.c = N ∧ y x.e = N+1 ∧ (∀ i, y i < N+2)) ∧
    (∀ y, Trace q (put x w) y →
      y x.a = N ∧ y x.b = N ∧ y x.c = N+1 ∧ y x.e = N+2 ∧ (∀ i, i < x.e → y i < N+2)) := by
  obtain ⟨hab,hbc,hce,hab',hbc',hce',hac,hbe⟩ := hx
  have qs : q ≤ s := by omega
  have pa : (put x w x.a).val = N := by
    simp [put, mark, show x.a ≠ x.e by omega]
  have pb : (put x w x.b).val = N := by
    simp [put, mark, show x.b ≠ x.e by omega]
  have pc : (put x w x.c).val = N := by
    simp [put, mark, show x.c ≠ x.e by omega]
  have pe : (put x w x.e).val = N+1 := by simp [put]
  constructor
  · intro y hy
    have ha : y x.a = N := by
      refine le_antisymm (stop hw le_rfl hy x.a N le_rfl pa.le ?_) (pa.ge.trans (hy.1 _))
      rintro j (rfl|rfl|rfl|rfl) hj ht <;> omega
    have hb : y x.b = N+1 := by
      have neq := hy.2.1 x.a x.b (by omega) hab'
      have low := pb.ge.trans (hy.1 _)
      refine le_antisymm (stop hw le_rfl hy x.b (N+1) (by omega) (by omega) ?_) (by omega)
      rintro j (rfl|rfl|rfl|rfl) hj ht <;> omega
    have hc : y x.c = N := by
      refine le_antisymm (stop hw le_rfl hy x.c N le_rfl pc.le ?_) (pc.ge.trans (hy.1 _))
      rintro j (rfl|rfl|rfl|rfl) hj ht <;> omega
    have he : y x.e = N+1 := by
      refine le_antisymm (stop hw le_rfl hy x.e (N+1) (by omega) pe.le ?_) (pe.ge.trans (hy.1 _))
      rintro j (rfl|rfl|rfl|rfl) hj ht <;> omega
    refine ⟨ha,hb,hc,he,?_⟩
    intro i
    by_contra! bad
    rcases separate hw le_rfl hy i (by omega) with rfl|rfl|rfl|rfl <;> omega
  · intro y hy
    have ha : y x.a = N := by
      refine le_antisymm (stop hw qs hy x.a N le_rfl pa.le ?_) (pa.ge.trans (hy.1 _))
      rintro j (rfl|rfl|rfl|rfl) hj ht <;> omega
    have hb : y x.b = N := by
      refine le_antisymm (stop hw qs hy x.b N le_rfl pb.le ?_) (pb.ge.trans (hy.1 _))
      rintro j (rfl|rfl|rfl|rfl) hj ht <;> omega
    have hc : y x.c = N+1 := by
      have neq := hy.2.1 x.b x.c hbc hbc'
      have low := pc.ge.trans (hy.1 _)
      refine le_antisymm (stop hw qs hy x.c (N+1) (by omega) (by omega) ?_) (by omega)
      rintro j (rfl|rfl|rfl|rfl) hj ht <;> omega
    have he : y x.e = N+2 := by
      have neq := hy.2.1 x.c x.e hce hce'
      have low := pe.ge.trans (hy.1 _)
      refine le_antisymm (stop hw qs hy x.e (N+2) (by omega) (by omega) ?_) (by omega)
      rintro j (rfl|rfl|rfl|rfl) hj ht <;> omega
    refine ⟨ha,hb,hc,he,?_⟩
    intro i hi
    by_contra! bad
    rcases separate hw qs hy i (by omega) with rfl|rfl|rfl|rfl <;> omega

/-- The first assignment. On the unbounded street, site N+2 is the first
site outside the finite street. Under the shorter meter the fourth marked
arrival reaches this site, and all earlier arrivals stay on the street. -/
theorem table (a b c e : Fin m) (w : Fin m → Fin N) (hw : Safe s w)
    (hab : a.val+q < b.val) (hbc : b.val < c.val) (hce : c.val < e.val)
    (hab' : b.val ≤ a.val+s) (hbc' : c.val ≤ b.val+q) (hce' : e.val ≤ c.val+q)
    (hac : a.val+s < c.val) (hbe : b.val+s < e.val) :
    let v : Fin m → Fin (N+2) := fun i =>
      if i = e then ⟨N+1,by omega⟩ else
      if i = a ∨ i = b ∨ i = c ∨ i = e then ⟨N,by omega⟩ else ⟨(w i).val,by omega⟩
    (∀ y, Trace s v y →
      y a = N ∧ y b = N+1 ∧ y c = N ∧ y e = N+1 ∧ (∀ i, y i < N+2)) ∧
    (∀ y, Trace q v y →
      y a = N ∧ y b = N ∧ y c = N+1 ∧ y e = N+2 ∧ (∀ i, i < e → y i < N+2)) :=
  first_rows (x := ⟨a,b,c,e⟩) (q := q) hw ⟨hab,hbc,hce,hab',hbc',hce',hac,hbe⟩

private lemma long_only {x : Four m} {w : Fin m → Fin N}
    (hw : Safe s w) (hx : Timing x q s) :
    Success s (put x w) ∧ ¬ Success q (put x w) := by
  obtain ⟨yes,no⟩ := first_rows hw hx
  constructor
  · obtain ⟨y,hy,_⟩ := existsUnique_trace s (put x w)
    exact success_iff.mpr ⟨y,hy,(yes y hy).2.2.2.2⟩
  · intro h
    obtain ⟨y,hy,hbound⟩ := success_iff.mp h
    exact (ne_of_lt (hbound x.e)) (no y hy).2.2.2.1

private abbrev Box (d : ℕ) := Fin d × Fin d × Fin d × Fin d

private def layout (hq : s+6*d ≤ 2*q) (hs : q+4*d ≤ s) (hm : q+s+5*d ≤ m)
    (u : Box d) : Four m where
  a := ⟨u.1.val, by omega⟩
  b := ⟨q+2*d+u.2.1.val, by omega⟩
  c := ⟨s+6*d+u.2.2.1.val, by omega⟩
  e := ⟨q+s+4*d+u.2.2.2.val, by omega⟩

private lemma timing (_hd : 0 < d) (hq : s+6*d ≤ 2*q)
    (hs : q+4*d ≤ s) (hm : q+s+5*d ≤ m) (u : Box d) :
    Timing (layout hq hs hm u) q s := by
  constructor <;> dsimp [layout] <;> omega

private lemma offset_inj (hq : s+6*d ≤ 2*q) (hs : q+4*d ≤ s) (hm : q+s+5*d ≤ m)
    (u v : Box d) (w w' : Fin m → Fin N)
    (h : put (layout hq hs hm u) w = put (layout hq hs hm v) w') : u = v := by
  let x := layout hq hs hm u
  let x' := layout hq hs hm v
  have keep (i : Fin m) (hi : mark x i) : mark x' i := by
    apply (put_high _ w' i).mp
    change put x w = put x' w' at h
    rw [← h]
    exact (put_high _ _ i).mpr hi
  have ha := keep x.a (by simp [mark])
  have hb := keep x.b (by simp [mark])
  have hc := keep x.c (by simp [mark])
  have he := keep x.e (by simp [mark])
  simp only [mark,x,x',layout,Fin.mk.injEq] at ha hb hc he
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

private def record (x : Four m) (w : Fin m → Fin N) : Box N :=
  (w x.a,w x.b,w x.c,w x.e)

private lemma recover {x : Four m} {w w' : Fin m → Fin N} (h : put x w = put x w')
    (h' : record x w = record x w') : w = w' := by
  funext i
  by_cases hi : mark x i
  · simp only [record, Prod.mk.injEq] at h'
    rcases hi with rfl|rfl|rfl|rfl
    · exact h'.1
    · exact h'.2.1
    · exact h'.2.2.1
    · exact h'.2.2.2
  · have eq := congrArg Fin.val (congrFun h i)
    rw [put_low w hi, put_low w' hi] at eq
    exact Fin.ext eq

private lemma box_card (d : ℕ) : Nat.card (Box d) = d^4 := by
  simp only [Box,Nat.card_prod,Nat.card_fin]
  simp [pow_succ,Nat.mul_assoc]

/-- The four arrival times are read from the letters in the two new sites.
Keep the four original background letters to obtain an injection. -/
theorem lower {m N q s d : ℕ} (hd : 0 < d) (hq : s+6*d ≤ 2*q)
    (hs : q+4*d ≤ s) (hm : q+s+5*d ≤ m) :
    d^4 * Shield.total m N s ≤ gap m (N+2) q s * N^4 := by
  let f : Box d × {w : Fin m → Fin N // Safe s w} →
      {a : Fin m → Fin (N+2) // Success s a ∧ ¬ Success q a} × Box N := fun p =>
    (⟨_, long_only p.2.property (timing hd hq hs hm p.1)⟩,
     record (layout hq hs hm p.1) p.2.val)
  have hf : Function.Injective f := by
    rintro ⟨u,w⟩ ⟨v,w'⟩ eq
    have h := congrArg (fun z => z.1.val) eq
    have h' := congrArg Prod.snd eq
    have huv := offset_inj hq hs hm u v w.val w'.val h
    subst v
    exact Prod.ext rfl (Subtype.ext (recover (x := layout hq hs hm u) h h'))
  have size := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_prod (α := {a : Fin m → Fin (N+2) // Success s a ∧ ¬ Success q a}),
    box_card, box_card] at size
  exact size

private abbrev Thin (q s d : ℕ) := Fin d × Fin (s-q) × Fin d × Fin d

private def thinLayout (hg : s ≤ q+d) (hm : 2*q+10*d ≤ m)
    (u : Thin q s d) : Four m where
  a := ⟨u.1.val, by omega⟩
  b := ⟨u.1.val + q + 1 + u.2.1.val, by omega⟩
  c := ⟨q + 5*d + u.2.2.1.val, by omega⟩
  e := ⟨2*q + 4*d + u.2.2.2.val, by omega⟩

private lemma thinTiming (_hd : 0 < d) (hq : 10*d ≤ q) (_hs : q < s)
    (hg : s ≤ q+d) (hm : 2*q+10*d ≤ m) (u : Thin q s d) :
    Timing (thinLayout hg hm u) q s := by
  constructor <;> dsimp [thinLayout] <;> omega

private lemma thinInj (hq : 10*d ≤ q) (hg : s ≤ q+d) (hm : 2*q+10*d ≤ m)
    (u v : Thin q s d)
    (keep : ∀ i, mark (thinLayout hg hm u) i → mark (thinLayout hg hm v) i) : u = v := by
  let x := thinLayout hg hm u
  let x' := thinLayout hg hm v
  change ∀ i, mark x i → mark x' i at keep
  have ha := keep x.a (by simp [mark])
  have hb := keep x.b (by simp [mark])
  have hc := keep x.c (by simp [mark])
  have he := keep x.e (by simp [mark])
  simp only [mark,x,x',thinLayout,Fin.mk.injEq] at ha hb hc he
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

private lemma thin_card (q s d : ℕ) : Nat.card (Thin q s d) = (s-q)*d^3 := by
  simp only [Thin,Nat.card_prod,Nat.card_fin]
  rw [Nat.mul_left_comm d (s-q)]
  simp [pow_succ,Nat.mul_assoc]

private def reversePut (x : Four m) (w : Fin m → Fin N) (i : Fin m) : Fin (N+2) :=
  if i = x.c then ⟨N,by omega⟩
  else if mark x i then ⟨N+1,by omega⟩ else ⟨(w i).val,by omega⟩

private lemma reverse_low (x : Four m) (w : Fin m → Fin N) (i : Fin m) (hi : ¬ mark x i) :
    (reversePut x w i).val = (w i).val := by
  have hc : i ≠ x.c := fun e => hi (Or.inr (Or.inr (Or.inl e)))
  simp [reversePut,hc,hi]

private lemma reverse_high (x : Four m) (w : Fin m → Fin N) (i : Fin m) :
    N ≤ (reversePut x w i).val ↔ mark x i := by
  by_cases h : mark x i
  · simp only [reversePut,ite_eq_left h]
    split <;> simp [h]
  · rw [reverse_low x w i h]
    simp [h]

private lemma reverse_rows {x : Four m} {w : Fin m → Fin N}
    (hw : Safe s w) (hx : Timing x q s) :
    (∀ y, Trace q (reversePut x w) y →
      y x.a = N+1 ∧ y x.b = N+1 ∧ y x.c = N ∧ y x.e = N+1 ∧ (∀ i, y i < N+2)) ∧
    (∀ y, Trace s (reversePut x w) y →
      y x.a = N+1 ∧ y x.b = N+2 ∧ (∀ i, i < x.b → y i < N+2)) := by
  obtain ⟨hab,hbc,hce,hab',_,_,_,hbe⟩ := hx
  have qs : q ≤ s := by omega
  have pa : (reversePut x w x.a).val = N+1 := by
    simp [reversePut,mark,show x.a ≠ x.c by omega]
  have pb : (reversePut x w x.b).val = N+1 := by
    simp [reversePut,mark,show x.b ≠ x.c by omega]
  have pc : (reversePut x w x.c).val = N := by simp [reversePut]
  have pe : (reversePut x w x.e).val = N+1 := by
    simp [reversePut,mark,show x.e ≠ x.c by omega]
  constructor
  · intro y hy
    have high := isolate hw qs hy (reverse_low x w) (reverse_high x w)
    have lucky (i : Fin m) (hi : mark x i)
        (free : ∀ j, mark x j → j.val < i.val → i.val ≤ j.val + q →
          y j ≠ (reversePut x w i).val) : y i = (reversePut x w i).val := by
      refine le_antisymm ?_ (hy.1 i)
      by_contra! h
      obtain ⟨j,hj,ht,he⟩ := hy.2.2 i _ le_rfl h
      have bound := (reverse_high x w i).mpr hi
      exact free j (high j (by omega)) hj ht he
    have ha : y x.a = N+1 := by
      refine (lucky x.a (by simp [mark]) ?_).trans pa
      rintro j (rfl|rfl|rfl|rfl) hj ht <;> omega
    have hb : y x.b = N+1 := by
      refine (lucky x.b (by simp [mark]) ?_).trans pb
      rintro j (rfl|rfl|rfl|rfl) hj ht <;> omega
    have hc : y x.c = N := by
      refine (lucky x.c (by simp [mark]) ?_).trans pc
      rintro j (rfl|rfl|rfl|rfl) hj ht <;> omega
    have he : y x.e = N+1 := by
      refine (lucky x.e (by simp [mark]) ?_).trans pe
      rintro j (rfl|rfl|rfl|rfl) hj ht <;> omega
    refine ⟨ha,hb,hc,he,?_⟩
    intro i
    by_contra! bad
    rcases high i (by omega) with rfl|rfl|rfl|rfl <;> omega
  · intro y hy
    have high := isolate hw le_rfl hy (reverse_low x w) (reverse_high x w)
    have ha : y x.a = N+1 := by
      refine le_antisymm ?_ (pa.ge.trans (hy.1 _))
      by_contra! h
      obtain ⟨j,hj,ht,he⟩ := hy.2.2 x.a _ pa.le h
      rcases high j (by omega) with rfl|rfl|rfl|rfl <;> omega
    have hb : y x.b = N+2 := by
      have neq := hy.2.1 x.a x.b (by omega) hab'
      have low := pb.ge.trans (hy.1 _)
      refine le_antisymm ?_ (by omega)
      by_contra! h
      obtain ⟨j,hj,ht,he⟩ := hy.2.2 x.b (N+2) (by omega) h
      rcases high j (by omega) with rfl|rfl|rfl|rfl <;> omega
    refine ⟨ha,hb,?_⟩
    intro i hi
    by_contra! bad
    rcases high i (by omega) with rfl|rfl|rfl|rfl <;> omega

/-- With the second assignment the short meter gives all four preferred
sites. Under the long meter the very first failure is the second marker. -/
theorem table_rev (a b c e : Fin m) (w : Fin m → Fin N) (hw : Safe s w)
    (hab : a.val+q < b.val) (hbc : b.val < c.val) (hce : c.val < e.val)
    (hab' : b.val ≤ a.val+s) (hbc' : c.val ≤ b.val+q) (hce' : e.val ≤ c.val+q)
    (hac : a.val+s < c.val) (hbe : b.val+s < e.val) :
    let v : Fin m → Fin (N+2) := fun i =>
      if i = c then ⟨N,by omega⟩ else
      if i = a ∨ i = b ∨ i = c ∨ i = e then ⟨N+1,by omega⟩ else ⟨(w i).val,by omega⟩
    (∀ y, Trace q v y →
      y a = N+1 ∧ y b = N+1 ∧ y c = N ∧ y e = N+1 ∧ (∀ i, y i < N+2)) ∧
    (∀ y, Trace s v y →
      y a = N+1 ∧ y b = N+2 ∧ (∀ i, i < b → y i < N+2)) :=
  reverse_rows (x := ⟨a,b,c,e⟩) (q := q) hw ⟨hab,hbc,hce,hab',hbc',hce',hac,hbe⟩

private lemma short_only {x : Four m} {w : Fin m → Fin N}
    (hw : Safe s w) (hx : Timing x q s) :
    Success q (reversePut x w) ∧ ¬ Success s (reversePut x w) := by
  obtain ⟨yes,no⟩ := reverse_rows hw hx
  constructor
  · obtain ⟨y,hy,_⟩ := existsUnique_trace q (reversePut x w)
    exact success_iff.mpr ⟨y,hy,(yes y hy).2.2.2.2⟩
  · intro h
    obtain ⟨y,hy,hbound⟩ := success_iff.mp h
    exact (ne_of_lt (hbound x.b)) (no y hy).2.1

private lemma thinCount {r t : ℕ}
    (hd : 0 < d) (hq : 10*d ≤ q) (hs : q < s) (hg : s ≤ q+d) (hm : 2*q+10*d ≤ m)
    (paint : Four m → (Fin m → Fin N) → Fin m → Fin (N+2))
    (low : ∀ x w i, ¬ mark x i → (paint x w i).val = (w i).val)
    (high : ∀ x w i, N ≤ (paint x w i).val ↔ mark x i)
    (good : ∀ x w, Safe s w → Timing x q s → Success t (paint x w) ∧ ¬ Success r (paint x w)) :
    (s-q)*d^3 * Shield.total m N s ≤ gap m (N+2) r t * N^4 := by
  let f : Thin q s d × {w : Fin m → Fin N // Safe s w} →
      {a : Fin m → Fin (N+2) // Success t a ∧ ¬ Success r a} × Box N := fun p =>
    (⟨_, good _ _ p.2.property (thinTiming hd hq hs hg hm p.1)⟩,
     record (thinLayout hg hm p.1) p.2.val)
  have hf : Function.Injective f := by
    rintro ⟨u,w⟩ ⟨v,w'⟩ eq
    have h : paint (thinLayout hg hm u) w.val = paint (thinLayout hg hm v) w'.val :=
      congrArg (fun z => z.1.val) eq
    have h' := congrArg Prod.snd eq
    have huv := thinInj hq hg hm u v (by
      intro i hi
      apply (high _ w'.val i).mp
      rw [← h]
      exact (high _ _ i).mpr hi)
    subst v
    let x := thinLayout hg hm u
    have back : put x w.val = put x w'.val := by
      funext i
      by_cases hi : mark x i
      · simp [put,hi]
      have same := congrArg Fin.val (congrFun h i)
      rw [low _ _ i hi,low _ _ i hi] at same
      exact Fin.ext (by rw [put_low w.val hi,put_low w'.val hi,same])
    exact Prod.ext rfl (Subtype.ext (recover back h'))
  have size := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_prod (α := {a : Fin m → Fin (N+2) // Success t a ∧ ¬ Success r a}),
    thin_card, box_card] at size
  exact size

/-- The first pair can be placed at any separation in (q,s].
The other offsets remain independent even for adjacent meters. -/
theorem thin {m N q s d : ℕ} (hd : 0 < d) (hq : 10*d ≤ q) (hs : q < s)
    (hg : s ≤ q+d) (hm : 2*q+10*d ≤ m) :
    (s-q)*d^3 * Shield.total m N s ≤ gap m (N+2) q s * N^4 :=
  thinCount hd hq hs hg hm put (fun _ w _ => put_low w) put_high (fun _ _ => long_only)

/-- The same times with the first two preferences moved to the last
site give a family that succeeds only under the shorter meter. -/
theorem thin_rev {m N q s d : ℕ} (hd : 0 < d) (hq : 10*d ≤ q) (hs : q < s)
    (hg : s ≤ q+d) (hm : 2*q+10*d ≤ m) :
    (s-q)*d^3 * Shield.total m N s ≤ gap m (N+2) s q * N^4 :=
  thinCount hd hq hs hg hm reversePut reverse_low reverse_high (fun _ _ => short_only)

end Markers
