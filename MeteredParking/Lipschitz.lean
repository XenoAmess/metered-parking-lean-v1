module

public import MeteredParking.Layers
public import MeteredParking.Series
public import MeteredParking.Windows
public import MeteredParking.Separated

@[expose] public section

namespace Lipschitz
open Finset Locality Metered Layers
open scoped Classical

variable {m n h K B M t s : ℕ}

lemma layer_bound (p : Conditions n s h K B) (hm : m ≤ M*n) (ht : h ≤ t) (k : ℕ) :
    ((layer m n t s k).card:ℝ) * h ≤
      (n:ℝ)^m * (↑(8*(K+2+1)*M : ℕ) : ℝ)^2 * ((s-t:ℕ):ℝ) *
        ((Screen.loss K B M ^ k + (k:ℝ)*((↑(8*(K+2+1)*M : ℕ) : ℝ)/(1-ratio K)^2) *
        ratio K ^ k)*((k:ℝ)+1)^4) := by
  have hr : 0 < ratio K := Real.exp_pos _
  have hx := Screen.nonneg K B M
  by_cases hk : k*k ≤ n
  · let H := 8*(K+2+1)*M
    have e := estimate (n:=n) (k:=k) p.block p.span ht (Screen.blocks p hm)
    have b := Windows.bound (W:=k) (J:=k) p hm hk
    calc
      _ ≤ ((closed m n h K k k).card:ℝ) * ((H:ℝ)*(k+1:ℝ)^2)^2 * ((s-t:ℕ):ℝ) := by
        exact_mod_cast e
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ ((H:ℝ)*(k+1:ℝ)^2)^2))
        (Nat.cast_nonneg (α:=ℝ) (s-t))
      _ = _ := by unfold H; ring
  have empty : layer m n t s k = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨both,non⟩ := mem_sdiff.mp ha
    obtain ⟨i,j,h₁,h₂,_,_⟩ := (mem_filter.mp (mem_inter.mp both).2).2
    exact non (mem_filter.mpr ⟨mem_univ _,i,j,h₁,h₂,by omega,by omega⟩)
  rw [empty,card_empty,Nat.cast_zero,zero_mul]
  positivity

/-- The probability of any change is at most a constant times the relative
meter difference throughout the interior, uniformly for bounded m/n. -/
theorem upper {ε : ℝ} (he : 0 < ε) (heu : ε < 1) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n m t s : ℕ, n₀ ≤ n → m ≤ M*n →
      ε*n ≤ (t:ℝ) → (s:ℝ) ≤ (1-ε)*n →
      ((changes m n t s).card:ℝ)*n ≤ (n:ℝ)^m * ((s-t:ℕ):ℝ) * C := by
  obtain ⟨K,B,hk,hb,hd⟩ :=
    parameter_choice (by linarith : 0 < 1-ε) (by linarith)
  let H := 8*(K+2+1)*M
  let z := (H:ℝ)/(1-ratio K)^2
  have hz : 0 ≤ z := by unfold z; positivity
  obtain ⟨X,hX,sum⟩ := Series.bound (Screen.nonneg K B M) (Screen.below K B M)
    (Real.exp_nonneg _) (ratio_lt K) hz
  let D := 4*(K+2+1)
  refine ⟨(H:ℝ)^2 * X * D + 1, by positivity, 2*(K+3)*(B+K+3), ?_⟩
  intro n m t s hn hm ht hs
  obtain ⟨h,p⟩ := setup hk hb hd hn hs
  have hsmall : h ≤ t := by
    have hd' : 1 ≤ ((K+3:ℕ):ℝ)*ε := by linarith
    have hfit : ((K+3:ℕ):ℝ)*h ≤ n := by exact_mod_cast p.demand.trans (Nat.sub_le _ _)
    have he' : (h:ℝ) ≤ (t:ℝ) := calc
      _ ≤ ((K+3:ℕ):ℝ)*ε*h := le_mul_of_one_le_left (by positivity) hd'
      _ = ε*(((K+3:ℕ):ℝ)*h) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hfit he.le).trans ht
    exact_mod_cast he'
  have total : (changes m n t s).card ≤ ∑ k ∈ range n, (layer m n t s k).card :=
    (card_le_card (cover p.block p.span)).trans card_biUnion_le
  have e := sum_le_sum (s:=range n) (fun k _ => layer_bound p hm hsmall k)
  rw [← sum_mul,← mul_sum] at e
  have all : ((changes m n t s).card:ℝ)*h ≤ (n:ℝ)^m * (H:ℝ)^2 * ((s-t:ℕ):ℝ) * X := by
    refine le_trans ?_ (e.trans (mul_le_mul_of_nonneg_left (sum n) (by positivity)))
    exact_mod_cast Nat.mul_le_mul_right h total
  calc
    _ ≤ ((changes m n t s).card:ℝ)*(D*h:ℕ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr p.length) (by positivity)
    _ = ((changes m n t s).card:ℝ)*h*D := by rw [Nat.cast_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right all (Nat.cast_nonneg (α:=ℝ) D)
    _ = (n:ℝ)^m * ((s-t:ℕ):ℝ) * ((H:ℝ)^2 * X * D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)

end Lipschitz
