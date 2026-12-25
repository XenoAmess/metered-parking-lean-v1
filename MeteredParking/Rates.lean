module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Rates

variable {m n s h B u X Y : ℕ}

private theorem block_ratio (hm : s+1 ≤ m) (hs : s < n) (hh : 0 < h)
    (hn : n ≤ 4*(u+1)*h) :
    (m+h-1)/h ≤ 8*(u+1)*(m/(s+1)) := by
  let q := m/(s+1)
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hm)
  have hmq : m ≤ 8*(u+1)*q*h := calc
    m ≤ (q+1)*(s+1) := by
      rw [Nat.succ_mul]
      exact (Nat.lt_div_mul_add (by omega)).le
    _ ≤ (2*q)*n := Nat.mul_le_mul (by omega) hs
    _ ≤ (2*q)*(4*(u+1)*h) := Nat.mul_le_mul_left _ hn
    _ = 8*(u+1)*q*h := by ring
  apply (Nat.div_le_iff_le_mul hh).mpr
  change m+h-1 ≤ 8*(u+1)*q*h+h-1
  omega

private theorem shifted_power {d : ℕ} {z a : ℝ} (hz : 0 < z) (ha : 0 ≤ a)
    (hd : (d : ℝ) ≤ z) : (z+a)^d ≤ z^d * Real.exp a := by
  have step : z+a ≤ z * Real.exp (a/z) := calc
    z+a = z * (a/z + 1) := by rw [mul_add, mul_div_cancel₀ _ hz.ne']; ring
    _ ≤ z * Real.exp (a/z) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hz.le
  calc
    (z+a)^d ≤ (z*Real.exp (a/z))^d := pow_le_pow_left₀ (by positivity) step _
    _ = z^d * Real.exp ((d:ℝ)*(a/z)) := by rw [mul_pow, Real.exp_natCast_mul]
    _ ≤ z^d * Real.exp a := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      calc
        (d:ℝ)*(a/z) ≤ z*(a/z) := mul_le_mul_of_nonneg_right hd (by positivity)
        _ = a := mul_div_cancel₀ _ hz.ne'

theorem cost_block (hB : B < n) (hb : h ≤ n-B) :
    (n:ℝ)^h * 2 ≤ ((n-B : ℕ) : ℝ)^h * Real.exp ((B:ℝ)+1) := by
  have hz : 0 < ((n-B : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hB)
  have hd : (h : ℝ) ≤ ((n-B : ℕ) : ℝ) := by exact_mod_cast hb
  have hp := shifted_power hz (Nat.cast_nonneg (α:=ℝ) B) hd
  rw [← Nat.cast_add, Nat.sub_add_cancel hB.le] at hp
  have ht : (2 : ℝ) ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  rw [Real.exp_add, ← mul_assoc]
  exact mul_le_mul hp ht (by norm_num) (by positivity)

theorem lower_rate {r q : ℕ} (hB : B < n) (hb : h ≤ n-B)
    (hlen : m ≤ r*h) (hr : r ≤ 8*(u+1)*q)
    (low : (n-B)^(h*r) ≤ 2^r*X*n^(r*h-m)) :
    (n:ℝ)^m ≤ (X:ℝ)*Real.exp (8*((u:ℝ)+1)*((B:ℝ)+1))^q := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : ((n-B : ℕ) : ℝ)^(h*r) ≤ (2:ℝ)^r*(X:ℝ)*(n:ℝ)^(r*h-m) := by
    exact_mod_cast low
  have he : Real.exp ((B:ℝ)+1)^r ≤ Real.exp (8*((u:ℝ)+1)*((B:ℝ)+1))^q := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hrc : (r:ℝ) ≤ 8*((u:ℝ)+1)*(q:ℝ) := by exact_mod_cast hr
    calc
      (r:ℝ)*((B:ℝ)+1) ≤ (8*((u:ℝ)+1)*(q:ℝ))*((B:ℝ)+1) :=
        mul_le_mul_of_nonneg_right hrc (by positivity)
      _ = (q:ℝ)*(8*((u:ℝ)+1)*((B:ℝ)+1)) := by ring
  apply le_of_mul_le_mul_right (a := (2:ℝ)^r*(n:ℝ)^(r*h-m)) _ (by positivity)
  calc
    (n:ℝ)^m * ((2:ℝ)^r*(n:ℝ)^(r*h-m)) = ((n:ℝ)^h * 2)^r := by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hlen, Nat.mul_comm r h, pow_mul, mul_pow]
      ring
    _ ≤ (((n-B : ℕ) : ℝ)^h * Real.exp ((B:ℝ)+1))^r :=
      pow_le_pow_left₀ (by positivity) (cost_block hB hb) _
    _ = ((n-B : ℕ) : ℝ)^(h*r) * Real.exp ((B:ℝ)+1)^r := by
      rw [mul_pow, pow_mul]
    _ ≤ (2^r*(X:ℝ)*(n:ℝ)^(r*h-m)) * Real.exp (8*((u:ℝ)+1)*((B:ℝ)+1))^q :=
      mul_le_mul hc he (by positivity) (by positivity)
    _ = (X:ℝ) * Real.exp (8*((u:ℝ)+1)*((B:ℝ)+1))^q * (2^r*(n:ℝ)^(r*h-m)) := by ring

private theorem upper_rate {L : ℝ} (hm : s+1 ≤ m) (hs : s < n)
    (high : Y ≤ ((n-s)*(n+1)^s)^(m/(s+1))*n^(m%(s+1)))
    (gap : ((n-s : ℕ) : ℝ)*Real.exp (1+L) < (n:ℝ)) :
    (Y:ℝ) * Real.exp L ^ (m/(s+1)) < (n:ℝ)^m := by
  let q := m/(s+1)
  let r := m%(s+1)
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hm)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hi : (Y:ℝ) ≤ (((n-s : ℕ) : ℝ)*((n:ℝ)+1)^s)^q*(n:ℝ)^r := by
    unfold q r
    exact_mod_cast high
  have hstep : ((n-s : ℕ) : ℝ)*((n:ℝ)+1)^s * Real.exp L < (n:ℝ)^(s+1) := calc
    _ ≤ ((n-s : ℕ) : ℝ)*((n:ℝ)^s*Real.exp 1) * Real.exp L := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact shifted_power hn (by norm_num) (by exact_mod_cast hs.le)
    _ = (n:ℝ)^s * (((n-s : ℕ) : ℝ) * Real.exp (1+L)) := by rw [Real.exp_add]; ring
    _ < (n:ℝ)^(s+1) := by rw [pow_succ]; exact mul_lt_mul_of_pos_left gap (by positivity)
  calc
    _ ≤ (((n-s : ℕ) : ℝ)*((n:ℝ)+1)^s)^q * (n:ℝ)^r * Real.exp L ^ q :=
      mul_le_mul_of_nonneg_right hi (by positivity)
    _ = (((n-s : ℕ) : ℝ)*((n:ℝ)+1)^s * Real.exp L)^q * (n:ℝ)^r := by rw [mul_pow]; ring
    _ < ((n:ℝ)^(s+1))^q * (n:ℝ)^r :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hstep (by positivity) (by omega)) (by positivity)
    _ = (n:ℝ)^m := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]

/-- Strict comparison from a padded lower bound and disjoint long-meter blocks. -/
theorem compare_counts {L : ℝ} (hm : s+1 ≤ m) (hs : s < n) (hh : 0 < h)
    (hB : B < n) (hb : h ≤ n-B) (hn : n ≤ 4*(u+1)*h)
    (low : (n-B)^(h*((m+h-1)/h)) ≤ 2^((m+h-1)/h)*X*n^(((m+h-1)/h)*h-m))
    (high : Y ≤ ((n-s)*(n+1)^s)^(m/(s+1))*n^(m%(s+1)))
    (gap : ((n-s : ℕ) : ℝ)*Real.exp (1+(8*((u:ℝ)+1)*((B:ℝ)+1)+L)) < (n:ℝ)) :
    (Y:ℝ) * Real.exp L ^ (m/(s+1)) < (X:ℝ) := by
  have hlen : m ≤ ((m+h-1)/h)*h := by
    have H := Nat.lt_div_mul_add (a := m+h-1) hh
    omega
  have small := lower_rate hB hb hlen (block_ratio hm hs hh hn) low
  have large := upper_rate hm hs high gap
  rw [Real.exp_add, mul_pow, mul_comm (_ ^ (m/(s+1))) (Real.exp L ^ _), ← mul_assoc] at large
  exact lt_of_mul_lt_mul_right (lt_of_lt_of_le large small) (by positivity)

/-- Insert the lower bound on the fraction of admissible blocks. -/
theorem pad_lower {r E : ℕ} (hE : (n-B)^h ≤ 2*E)
    (prod : E^r ≤ X*n^(r*h-m)) : (n-B)^(h*r) ≤ 2^r*X*n^(r*h-m) := by
  rw [pow_mul, mul_assoc]
  calc
    _ ≤ (2*E)^r := Nat.pow_le_pow_left hE _
    _ = 2^r*E^r := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ prod

end Rates
