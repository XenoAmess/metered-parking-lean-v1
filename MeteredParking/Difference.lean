module

public import MeteredParking.Markers
public import MeteredParking.Survival
public import MeteredParking.GapCost

@[expose] public section

namespace Difference
open Shield WordModel Markers

variable {D M n m t s q d h : ℕ}

private lemma split_count {P Q T : (Fin m → Fin n) → Prop}
    (incl : ∀ w, P w → T w) (other : ∀ w, Q w → T w) (disj : ∀ w, P w → Q w → False) :
    Nat.card {w // P w} + Nat.card {w // Q w} ≤ Nat.card {w // T w} := by
  let f : {w // P w} ⊕ {w // Q w} → {w // T w} :=
    Sum.elim (fun w => ⟨w.val,incl _ w.property⟩) (fun w => ⟨w.val,other _ w.property⟩)
  rw [← Nat.card_sum]
  apply Nat.card_le_card_of_injective f
  rintro (⟨w,hw⟩|⟨w,hw⟩) (⟨v,hv⟩|⟨v,hv⟩) e <;>
    have he : w = v := congrArg (fun a : {w // T w} => a.val) e <;> subst v
  · rfl
  · exact False.elim (disj _ hw hv)
  · exact False.elim (disj _ hv hw)
  · rfl

theorem missing (m n : ℕ) (le : q ≤ s) :
    common m n s + gap m n q s ≤ count m n s :=
  split_count (fun _ w => w s le_rfl) (fun _ w => w.1) (fun _ p w => w.2 (p q le))

theorem extra (m n : ℕ) (le : q ≤ s) :
    count m n q + gap m n q s ≤ possible m n q :=
  split_count (fun _ w => ⟨q, le_rfl, w⟩) (fun _ w => ⟨s, le, w.1⟩) (fun _ p w => w.2 p)

private lemma rounding (hd : 2 ≤ D) (hn : 2*D ≤ n) :
    0 < n / D ∧ n ≤ 2*D*(n/D) := by
  have hp : 0 < D := by omega
  have he := Nat.div_pos (show D ≤ n by omega) hp
  have hv := Nat.lt_div_mul_add (a:=n) hp
  have hlow := Nat.le_mul_of_pos_right D he
  rw [Nat.mul_comm (n/D)] at hv
  rw [Nat.mul_assoc]
  omega

def Spread (m n q s d : ℕ) : Prop :=
  s+4*d ≤ n ∧ s+6*d ≤ 2*q ∧ q+4*d ≤ s ∧ q+s+5*d ≤ m

/-- In the interior of the four-marker region, a fixed fraction of all words
succeeds at s and fails at q. The bound is independent of all four parameters. -/
theorem positive (hd : 2 ≤ D) (M : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n m q s : ℕ, n₀ ≤ n → m ≤ M*n →
      Spread m n q s (n/D) → (n:ℝ)^m / K ≤ (gap m n q s:ℝ) := by
  have hp : (1:ℝ) < D := by exact_mod_cast hd
  have hd' : (0:ℝ) < D := by linarith
  have ha : 0 < 1-1/(D:ℝ) := by
    rw [sub_pos,div_lt_iff₀ hd',one_mul]
    exact hp
  obtain ⟨C,hc,n₀,low⟩ := Metered.safe_lower ha (sub_lt_self _ (by positivity))
  have hk : 0 < GapCost.cost C D M := by unfold GapCost.cost; positivity
  refine ⟨GapCost.cost C D M,hk,n₀+2*D,by omega,?_⟩
  rintro n m q s hn hm ⟨hs,hq,hqs,hms⟩
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  obtain ⟨dpos,hi⟩ := rounding hd (show 2*D ≤ N+2 by omega)
  have dens : (s:ℝ) ≤ (1-1/(D:ℝ))*N := by
    have hz : N ≤ (N-s)*D := calc
      _ ≤ 2*D*((N+2)/D) := by omega
      _ = (2*((N+2)/D))*D := by ring
      _ ≤ (N-s)*D := Nat.mul_le_mul_right _ (by omega)
    have hz' : (N:ℝ) ≤ ((N:ℝ)-s)*D := by
      rw [← Nat.cast_sub (by omega : s ≤ N)]
      exact_mod_cast hz
    rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul,le_sub_comm,div_le_iff₀ hd']
    exact hz'
  have hlow := low N s m (by omega) dens (by omega)
  rw [div_le_iff₀ hk,Nat.cast_add,Nat.cast_ofNat]
  exact GapCost.lower hm (by omega) hi hc hlow (Markers.lower dpos hq hqs hms)

end Difference
