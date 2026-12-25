module

public import MeteredParking.Negative
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Bands
open Finset
open scoped Classical

variable {n m W J : ℕ}

def band (n b W : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => i.val < b ∧ b ≤ i.val+W)

private noncomputable def allAt (E : ℕ → Finset (Fin m → Fin n)) (W J : ℕ) :=
  univ.filter (fun a : Fin m → Fin n => ∀ j < J, a ∈ E (n-j*W))

private lemma step (E : ℕ → Finset (Fin m → Fin n)) :
    allAt E W (J+1) = allAt E W J ∩ E (n-J*W) := by
  ext a
  simp only [allAt, mem_filter, mem_univ, true_and, mem_inter]
  exact ⟨fun h => ⟨fun j hj => h j (by omega),h J (by omega)⟩,
    fun ⟨g,h⟩ j hj => if e : j = J then e.symm ▸ h else g j (by omega)⟩

private lemma allUp (E : ℕ → Finset (Fin m → Fin n))
    (up : ∀ b ≤ n, Negative.Up (E b) (band n b W)) :
    Negative.Up (allAt E W J) (band n n (J*W)) := by
  intro w hw v hv
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro j hj
  apply up _ (Nat.sub_le _ _) w ((mem_filter.mp hw).2 j hj)
  intro i hi
  apply hv
  have he := Nat.mul_le_mul_right W hj
  rw [Nat.succ_mul] at he
  have h := (mem_filter.mp hi).2.2
  exact mem_filter.mpr ⟨mem_univ _,(w i).isLt,by omega⟩

private lemma distinct (n J W : ℕ) :
    Disjoint (band n n (J*W)) (band n (n-J*W) W) := by
  apply disjoint_left.mpr
  intro i hi hj
  have h₁ := (mem_filter.mp hi).2.2
  have h₂ := (mem_filter.mp hj).2.1
  omega

/-- All J disjoint bands are bad with probability at most r^J. -/
theorem bound {n m W J : ℕ} {r : ℝ} (hn : 0 < n) (hw : J*W ≤ n) (hr : 0 ≤ r)
    (E : ℕ → Finset (Fin m → Fin n))
    (up : ∀ b ≤ n, Negative.Up (E b) (band n b W))
    (size : ∀ b ≤ n, ((E b).card:ℝ) ≤ (n:ℝ)^m * r) :
    ((univ.filter (fun a : Fin m → Fin n => ∀ j < J, a ∈ E (n-j*W))).card:ℝ) ≤
      (n:ℝ)^m * r^J := by
  change ((allAt E W J).card:ℝ) ≤ _
  induction J with
  | zero => simp [allAt]
  | succ J ih =>
    rw [Nat.succ_mul] at hw
    have le := ih (by omega)
    rw [step]
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
    apply le_of_mul_le_mul_right _ (pow_pos hp m)
    have h := Negative.correlation (allUp (J:=J) E up)
      (up (n-J*W) (Nat.sub_le _ _)) (distinct n J W)
    calc
      _ ≤ ((allAt E W J).card:ℝ) * (E (n-J*W)).card := by exact_mod_cast h
      _ ≤ ((n:ℝ)^m * r^J) * ((n:ℝ)^m * r) :=
        mul_le_mul le (size _ (Nat.sub_le _ _)) (by positivity) (by positivity)
      _ = _ := by ring

end Bands
