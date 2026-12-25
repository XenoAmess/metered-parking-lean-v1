module

public import MeteredParking.Lipschitz
public import MeteredParking.Markers
public import MeteredParking.Thin

@[expose] public section

namespace Sharp
open Finset Markers Locality WordModel
open scoped Classical

private theorem incl {m n q s v u : ℕ} (lo : q ≤ v) (hi : v ≤ s) (lo' : q ≤ u) (hi' : u ≤ s) :
    gap m n v u ≤ (changes m n q s).card := by
  rw [← Nat.card_eq_finsetCard]
  let f : {a : Fin m → Fin n // Success u a ∧ ¬ Success v a} → ↥(changes m n q s) :=
    fun a => ⟨a.val,mem_filter.mpr ⟨mem_univ _,u,v,lo',hi',lo,hi,a.property⟩⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h =>
    Subtype.ext (congrArg (fun x : ↥(changes m n q s) => x.val) h))

/-- Each direction of change has the same order as the probability of
any change, even when the interval contains just two consecutive meters. -/
theorem scale {ε : ℝ} (he : 0 < ε) (heu : ε < 1) (M : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∃ n₀ : ℕ,
    ∀ n m t s : ℕ, n₀ ≤ n → m ≤ M*n → ε*n ≤ (t:ℝ) → t < s →
      (s:ℝ) ≤ (1-ε)*n → (s:ℝ) ≤ t+δ*n → 2*(t:ℝ)+ε*n ≤ (m:ℝ) →
      (∀ v u : ℕ, (v=t ∧ u=s ∨ v=s ∧ u=t) →
        (n:ℝ)^m * ((s-t:ℕ):ℝ) * c ≤ (gap m n v u:ℝ) * n ∧
        gap m n v u ≤ (changes m n t s).card) ∧
      ((changes m n t s).card:ℝ)*n ≤ (n:ℝ)^m * ((s-t:ℕ):ℝ) * C := by
  obtain ⟨X,hX,δ,hδ,N,low⟩ := Thin.lower he heu M
  obtain ⟨C,hC,N',high⟩ := Lipschitz.upper he heu M
  refine ⟨1/X,C,δ,by positivity,hC,hδ,N+N',?_⟩
  intro n m t s hn hm ht hts hs close len
  refine ⟨?_,high n m t s (by omega) hm ht hs⟩
  intro v u hu
  constructor
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ hX]
    apply low n m t s _ (by omega) hm ht hts hs close len
    rintro N d rfl hd hq hg hl
    rcases hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact thin hd hq hts hg hl
    · exact thin_rev hd hq hts hg hl
  · exact incl (by omega) (by omega) (by omega) (by omega)

end Sharp
