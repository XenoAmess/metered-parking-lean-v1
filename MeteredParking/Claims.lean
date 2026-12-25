module

public import MeteredParking.Mass
public import MeteredParking.Rates

@[expose] public section

namespace Metered
open Finset WordModel

variable {m n t s h K B : ℕ}

structure Conditions (n t h K B : ℕ) : Prop where
  pos : 0 < K
  block : 0 < h
  reserve : Reserve K B
  room : B < n
  demand : (K+2+1)*h ≤ n-B
  length : n ≤ 4*(K+2+1)*h
  span : t+h ≤ K*h

lemma Conditions.fits (p : Conditions n t h K B) : h ≤ n-B :=
  le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < K+2+1)) p.demand

theorem many (p : Conditions n t h K B) :
    ∃ E : Finset (Fin h → Fin n), (∀ w ∈ E, Admissible w K) ∧ (n-B)^h ≤ 2 * E.card :=
  allowed (Nat.sub_le _ _) (half p.pos (Nat.sub_pos_of_lt p.room) p.demand
    (Nat.sub_add_cancel p.room.le) p.reserve)

theorem padded (p : Conditions n t h K B) (m : ℕ) :
    (n-B)^(h*((m+h-1)/h)) ≤ 2^((m+h-1)/h)*Shield.total m n t*n^(((m+h-1)/h)*h-m) := by
  obtain ⟨E,ok,sz⟩ := many p
  exact Rates.pad_lower sz (block_lower p.block p.span E ok)

noncomputable def cost (K B : ℕ) : ℝ := 8*((↑(K+2 : ℕ) : ℝ)+1)*((B:ℝ)+1)

theorem subword (hK : 0 < K) {w : Fin h → Fin n} (ok : Admissible w K)
    (g : Fin m → Fin h) (inj : Function.Injective g) (t : ℕ) :
    Shield.Safe t (fun i => w (g i)) := by
  let a := fun i => w (g i)
  intro y hr hf
  have sp : Flux.Span (fun _ : Fin m => 0) t K :=
    ⟨fun _ _ _ => le_rfl,fun _ _ _ _ => by simpa⟩
  refine Flux.safe ?_ sp hr hf
  intro b l x hl hx
  have hs : (Flux.demand a (Flux.bucket (fun _ => 0) b) l x).card ≤
      (Flux.demand w univ l x).card :=
    card_le_card_of_injOn g
      (fun _ he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩) inj.injOn
  exact (Nat.mul_le_mul_left _ hs).trans (ok l x hl hx)

theorem long_lower (p : Conditions n t h K B) (hm : h ≤ m) :
    (n : ℝ)^m ≤ (Shield.total m n t : ℝ) * Real.exp (cost K B * (m : ℝ) / n) := by
  let r := (m+h-1)/h
  have hp := p.block
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) p.room)
  have hlen : m ≤ r*h := by
    have he := Nat.lt_div_mul_add (a := m+h-1) hp
    unfold r
    omega
  have hr : r * n ≤ 8*(K+2+1)*m := calc
    _ ≤ r*(4*(K+2+1)*h) := Nat.mul_le_mul_left _ p.length
    _ = 4*(K+2+1)*(r*h) := by ring
    _ ≤ 4*(K+2+1)*(2*m) := by
      have he := Nat.div_mul_le_self (m+h-1) h
      exact Nat.mul_le_mul_left _ (by unfold r; omega)
    _ = _ := by ring
  have he : Real.exp ((B:ℝ)+1)^r ≤ Real.exp (cost K B * (m:ℝ) / n) := by
    rw [← Real.exp_natCast_mul,Real.exp_le_exp,le_div_iff₀ hn]
    have hr' : (r:ℝ)*n ≤ 8*((↑(K+2:ℕ):ℝ)+1)*m := by exact_mod_cast hr
    unfold cost
    linarith only [mul_le_mul_of_nonneg_right hr' (show 0 ≤ (B:ℝ)+1 by positivity)]
  have hc : ((n-B : ℕ) : ℝ)^(h*r) ≤ (2:ℝ)^r*(Shield.total m n t:ℝ)*(n:ℝ)^(r*h-m) := by
    exact_mod_cast padded p m
  apply le_of_mul_le_mul_right (a := (2:ℝ)^r*(n:ℝ)^(r*h-m)) _ (by positivity)
  calc
    _ = ((n:ℝ)^h * 2)^r := by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hlen, Nat.mul_comm r h, pow_mul, mul_pow]
      ring
    _ ≤ (((n-B : ℕ) : ℝ)^h * Real.exp ((B:ℝ)+1))^r :=
      pow_le_pow_left₀ (by positivity) (Rates.cost_block p.room p.fits) _
    _ = ((n-B : ℕ) : ℝ)^(h*r) * Real.exp ((B:ℝ)+1)^r := by rw [mul_pow, pow_mul]
    _ ≤ (2^r*(Shield.total m n t:ℝ)*(n:ℝ)^(r*h-m)) * Real.exp (cost K B * (m:ℝ) / n) :=
      mul_le_mul hc he (by positivity) (by positivity)
    _ = _ := by ring

end Metered
