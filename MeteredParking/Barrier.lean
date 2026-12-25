module

public import MeteredParking.Flux
public import MeteredParking.WordModel

@[expose] public section

namespace Barrier
open Finset WordModel

variable {n m K h t s b : ℕ} {a : Fin m → Fin n}

def Clear (a : Fin m → Fin n) (h K b : ℕ) : Prop :=
  ∀ j l x : ℕ, l < x → x ≤ b →
    Flux.scale K * (K+2) * (Flux.demand a (Flux.bucket (fun i => i.val / h) j) l x).card ≤
      Flux.scale K * (x-l) + (b-x)

/-- Keep all arrival times. Move the low letters to a translated street
and park the other letters at a dummy site far to its left. -/
theorem below {y : Fin m → ℕ} (hh : 0 < h) (span : s+h ≤ K*h) (ht : t ≤ s)
    (ok : Clear a h K b) (hy : Trace t a y) :
    ∀ i, (a i).val < b → y i < b := by
  let M := Flux.scale K * (K+2) * m + 1
  have hM : 0 < M := by unfold M; omega
  let w (i : Fin m) : Fin (M+b) :=
    if hl : (a i).val < b then ⟨M+(a i).val,by omega⟩ else ⟨0,by omega⟩
  let v (i : Fin m) := if (a i).val < b then M + min (y i) b else 0
  let f (i : Fin m) := i.val / h
  have good : Flux.Good w f K := by
    intro j l x hl hx
    let S := Flux.demand w (Flux.bucket f j) l x
    by_cases hz : l = 0
    · have hc : S.card ≤ m := by simpa using card_le_card (subset_univ S)
      have hA : 1 ≤ Flux.scale K := by
        change 0 < Flux.scale K
        unfold Flux.scale
        positivity
      have he := Nat.mul_le_mul_right x hA
      rw [Nat.one_mul] at he
      have hc' := Nat.mul_le_mul_left (Flux.scale K * (K+2)) hc
      change Flux.scale K * (K+2) * S.card ≤ _
      rw [hz,Nat.sub_zero]
      unfold M at *
      omega
    have low (i : Fin m) (hi : i ∈ S) : (a i).val < b ∧
        l ≤ M + (a i).val ∧ M + (a i).val < x := by
      have he := (mem_filter.mp hi).2
      by_cases hlow : (a i).val < b
      · exact ⟨hlow,by simpa [w,hlow] using he⟩
      · simp only [w, dite_eq_right hlow] at he
        omega
    by_cases ne : S.Nonempty
    · obtain ⟨i,hi⟩ := ne
      have hi' := low i hi
      have sub : S ⊆ Flux.demand a (Flux.bucket f j) (l-M) (x-M) := by
        intro r hr
        have he := low r hr
        exact mem_filter.mpr ⟨(mem_filter.mp hr).1,by omega⟩
      have ha := (Nat.mul_le_mul_left (Flux.scale K * (K+2)) (card_le_card sub)).trans
        (ok j (l-M) (x-M) (by omega) (by omega))
      exact ha.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega))
    · change Flux.scale K * (K+2) * S.card ≤ _
      simp [not_nonempty_iff_eq_empty.mp ne]
  have right (i : Fin m) : (w i).val ≤ v i := by
    have h := hy.1 i
    by_cases lo : (a i).val < b
    · simp only [w,v,dite_eq_left lo,ite_eq_left lo]
      omega
    · simp [w,v,lo]
  have first (i : Fin m) (z : ℕ) (hp : (w i).val ≤ z) (hz : z < v i) :
      ∃ j : Fin m, j.val < i.val ∧ i.val ≤ j.val + s ∧ v j = z := by
    by_cases hi : (a i).val < b
    · simp only [w, dite_eq_left hi] at hp
      simp only [v, ite_eq_left hi] at hz
      obtain ⟨j,hj,hji,he⟩ := hy.2.2 i (z-M) (by omega) (by omega)
      have hr := hy.1 j
      have lo : (a j).val < b := by omega
      refine ⟨j,hj,by omega,?_⟩
      simp only [v,ite_eq_left lo]
      omega
    · simp [v,hi] at hz
  intro i hi
  have hi' := Flux.safe good (Flux.span_blocks hh span) right first i
  simp only [v,ite_eq_left hi] at hi'
  omega

/-- A clear cut shields the upper sites from all lower preferences.
The two meters agree on the upper sites if no pair there changes overlap. -/
theorem same (hh : 0 < h) (span : s+h ≤ K*h) (ht : t ≤ s) (hb : b ≤ n)
    (ok : Clear a h K b)
    (no : ∀ i j : Fin m, i.val + t < j.val → j.val ≤ i.val + s →
      b ≤ (a i).val → b ≤ (a j).val → False) :
    WordModel.Success t a ↔ WordModel.Success s a := by
  obtain ⟨y,hy,uy⟩ := existsUnique_trace t a
  obtain ⟨z,hz,uz⟩ := existsUnique_trace s a
  have lowy := below hh span ht ok hy
  have lowz := below hh span le_rfl ok hz
  have high (i : Fin m) (hi : b ≤ (a i).val) : y i = z i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rcases lt_trichotomy (y i) (z i) with h | h | h
      · obtain ⟨j,hj,hji,he⟩ := hz.2.2 i _ (hy.1 i) h
        have lo : b ≤ (a j).val := by
          by_contra! bad
          have := lowz j bad
          have := hy.1 i
          omega
        have near : i.val ≤ j.val + t := le_of_not_gt (fun h' => no j i h' hji lo hi)
        exact False.elim (hy.2.1 j i hj near ((ih j hj lo).trans he))
      · exact h
      · obtain ⟨j,hj,hji,he⟩ := hy.2.2 i _ (hz.1 i) h
        have lo : b ≤ (a j).val := by
          by_contra! bad
          have := lowy j bad
          have := hz.1 i
          omega
        exact False.elim (hz.2.1 j i hj (by omega) ((ih j hj lo).symm.trans he))
  rw [success_iff,success_iff]
  constructor
  · rintro ⟨w,hw,hbound⟩
    rw [uy w hw] at hbound
    refine ⟨z,hz,fun i => ?_⟩
    rcases lt_or_ge (a i).val b with hi|hi
    · exact (lowz _ hi).trans_le hb
    · rw [← high i hi]
      exact hbound i
  · rintro ⟨w,hw,hbound⟩
    rw [uz w hw] at hbound
    refine ⟨y,hy,fun i => ?_⟩
    rcases lt_or_ge (a i).val b with hi|hi
    · exact (lowy _ hi).trans_le hb
    · rw [high i hi]
      exact hbound i

end Barrier
