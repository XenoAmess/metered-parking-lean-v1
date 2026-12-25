module

public import MeteredParking.WordModel
public import MeteredParking.BlockCount

@[expose] public section

namespace Shield
open WordModel

variable {m n t s : ℕ} {a : Fin m → Fin n}

/-- A certificate involving only the possible blockers of each search. -/
def Safe (t : ℕ) (a : Fin m → Fin n) : Prop :=
  ∀ y : Fin m → ℕ, (∀ i, (a i).val ≤ y i) →
    (∀ (i : Fin m) (z : ℕ), (a i).val ≤ z → z < y i →
      ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + t ∧ y j = z) →
    ∀ i, y i < n

noncomputable def total (m n t : ℕ) := Nat.card {a : Fin m → Fin n // Safe t a}

def Every (t : ℕ) (a : Fin m → Fin n) := ∀ r : ℕ, r ≤ t → Success r a
def SomeLong (s : ℕ) (a : Fin m → Fin n) := ∃ r : ℕ, s ≤ r ∧ Success r a

noncomputable def common (m n t : ℕ) := Nat.card {a : Fin m → Fin n // Every t a}
noncomputable def possible (m n s : ℕ) := Nat.card {a : Fin m → Fin n // SomeLong s a}

theorem safe_every (h : Safe t a) : Every t a := by
  intro r hr
  obtain ⟨y,hy,_⟩ := existsUnique_trace r a
  refine success_iff.mpr ⟨y,hy,h y hy.1 ?_⟩
  intro i z h1 h2
  obtain ⟨j,hj,hi,e⟩ := hy.2.2 i z h1 h2
  exact ⟨j,hj,by omega,e⟩

theorem include_count {P Q : (Fin m → Fin n) → Prop} (h : ∀ w, P w → Q w) :
    Nat.card {w // P w} ≤ Nat.card {w // Q w} :=
  Nat.card_le_card_of_injective (fun w => ⟨w.val,h w.val w.property⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun v : {w // Q w} => v.val) e))

theorem safe_le (m n t : ℕ) : total m n t ≤ common m n t :=
  include_count fun _ h => safe_every h

theorem common_le (m n t : ℕ) : common m n t ≤ count m n t :=
  include_count fun _ h => h t le_rfl

theorem le_possible (m n s : ℕ) : count m n s ≤ possible m n s :=
  include_count fun _ h => ⟨s,le_rfl,h⟩

theorem common_anti (m n : ℕ) : Antitone (common m n) := by
  intro i j hij
  exact include_count fun _ h r hr => h r (hr.trans hij)

theorem possible_anti (m n : ℕ) : Antitone (possible m n) := by
  intro i j hij
  apply include_count
  rintro w ⟨r,hr,hw⟩
  exact ⟨r,hij.trans hr,hw⟩

theorem possible_bound (m n t : ℕ) : possible m n t ≤ n^m := by
  have h := Nat.card_le_card_of_injective
    (Subtype.val : {w : Fin m → Fin n // SomeLong t w} → Fin m → Fin n) Subtype.val_injective
  rwa [Nat.card_fun, Nat.card_fin, Nat.card_fin] at h

theorem common_bound (m n t : ℕ) : common m n t ≤ n^m :=
  (common_le m n t).trans ((le_possible m n t).trans (possible_bound m n t))

theorem upper (m n s : ℕ) :
    possible m n s ≤ ((n-s)*(n+1)^s)^(m/(s+1))*n^(m%(s+1)) := by
  refine le_trans (include_count ?_) (BlockCount.relaxed_bound m n s)
  rintro w ⟨r,hr,y,hy,hi,_⟩
  exact ⟨y,hy,fun i j hij h => hi i j hij (by omega)⟩

theorem common_initial (h : m ≤ t+1) : common m n t = count m n t :=
  le_antisymm (common_le m n t) (include_count fun _ hw _ _ => success_of_short h hw)

theorem possible_initial (h : m ≤ s+1) : possible m n s = count m n s := by
  refine le_antisymm (include_count ?_) (le_possible m n s)
  rintro w ⟨r,hr,hw⟩
  exact success_of_short (by omega) hw

theorem initial (hm : m ≤ s+1) (ht : t < n) (hs : t < s) :
    possible m n s ≤ common m n t ∧ (possible m n s < common m n t ↔ t+2 ≤ m) := by
  classical
  rw [possible_initial hm]
  have incl : ∀ w : Fin m → Fin n, Success s w → Every t w :=
    fun _ hw _ _ => success_of_short hm hw
  refine ⟨include_count incl,fun lt => ?_,fun h => ?_⟩
  · exact ((strict_short_iff hm).mp (lt.trans_le (common_le m n t))).2
  obtain ⟨w,hw,_,bad⟩ := constant_witness ht hs h
  have hall : Every t w := by
    intro r hr
    exact success_of_low (fun i => by rw [hw]; omega)
  let f : {v : Fin m → Fin n // Success s v} → {v : Fin m → Fin n // Every t v} :=
    fun v => ⟨v.val,incl v.val v.property⟩
  unfold common count
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_of_notMem f
    (fun _ _ e => Subtype.ext (congrArg (fun v : {w : Fin m → Fin n // Every t w} => v.val) e)) (b := ⟨w,hall⟩)
  rintro ⟨v,hv⟩
  have he : v.val = w := congrArg Subtype.val hv
  exact bad (he ▸ v.property)

theorem full (hn : n ≤ s) (ht : t < n) (hm : s+1 < m) :
    possible m n s < common m n t := by
  have hzero : IsEmpty {a : Fin m → Fin n // SomeLong s a} := by
    refine ⟨?_⟩
    rintro ⟨a,r,hr,hw⟩
    exact impossible (hn.trans hr) (by omega) hw
  obtain ⟨w,hw,_,_⟩ := constant_witness ht (s:=s) (m:=m) (by omega) (by omega)
  have hall : Every t w := fun _ hr => success_of_low (fun i => by rw [hw]; omega)
  have : Nonempty {a : Fin m → Fin n // Every t a} := ⟨⟨w,hall⟩⟩
  unfold possible common
  rw [Nat.card_of_isEmpty]
  exact Nat.card_pos

end Shield
