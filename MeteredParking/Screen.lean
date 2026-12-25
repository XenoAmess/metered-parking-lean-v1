module

public import MeteredParking.Claims

@[expose] public section
open Finset
open scoped Classical

namespace Screen
open Metered

variable {m n b h t K B W M : ℕ}

/-- An overloaded interval entirely in the last W sites ending just before b. -/
noncomputable def crowded (m n h K W b : ℕ) : Finset (Fin m → Fin n) :=
  univ.filter fun a => ∃ j l x : ℕ, l < x ∧ x ≤ b ∧ b ≤ l+W ∧
    Flux.scale K * (x-l) + (b-x) <
      Flux.scale K * (K+2) * (Flux.demand a (Flux.bucket (fun i => i.val / h) j) l x).card

private def move (hb : b ≤ n) (x : Fin n) : Fin n :=
  if h : x.val < n-b then ⟨x.val+b,by omega⟩ else ⟨x.val-(n-b),by omega⟩

private theorem move_inj (hb : b ≤ n) : Function.Injective (move hb) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  unfold move at h
  split at h <;> split at h <;> dsimp at h <;> omega

private theorem avoid (hb : b ≤ n) {a : Fin m → Fin n}
    (g : Flux.Good a (fun i => i.val / h) K) :
    (fun i => move hb (a i)) ∉ crowded m n h K W b := by
  intro mem
  obtain ⟨_,j,l,x,hl,hx,_,bad⟩ := mem_filter.mp mem
  have hle : Flux.demand (fun i => move hb (a i)) (Flux.bucket (fun i => i.val / h) j) l x ⊆
      Flux.demand a (Flux.bucket (fun i => i.val / h) j) (n-b+l) (n-b+x) := by
    intro i hi
    obtain ⟨hi,h1,h2⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,?_⟩
    simp only [move] at h1 h2
    split at h1 <;> split at h2 <;> dsimp at h1 h2 <;> omega
  have hg := g j (n-b+l) (n-b+x) (by omega) (by omega)
  rw [show n-b+x-(n-b+l) = x-l by omega,show n-(n-b+x) = b-x by omega] at hg
  exact not_lt.mpr ((Nat.mul_le_mul_left _ (card_le_card hle)).trans hg) bad

theorem blocks (p : Conditions n t h K B) (hm : m ≤ M*n) :
    (m+h-1)/h ≤ 8*(K+2+1)*M := by
  have hp := p.block
  have he : m ≤ 8*(K+2+1)*M*h := calc
    m ≤ M*(4*(K+2+1)*h) := hm.trans (Nat.mul_le_mul_left M p.length)
    _ ≤ 2*(M*(4*(K+2+1)*h)) := by omega
    _ = _ := by ring
  apply (Nat.div_le_iff_le_mul hp).mpr
  omega

noncomputable def loss (K B M : ℕ) := 1 - 1 / Real.exp (cost K B)^M

theorem below (K B M : ℕ) : loss K B M < 1 := sub_lt_self _ (by positivity)

theorem nonneg (K B M : ℕ) : 0 ≤ loss K B M := by
  have h : 1 ≤ Real.exp (cost K B) := Real.one_le_exp (by unfold cost; positivity)
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact one_le_pow₀ h))

/-- Rotating a good word puts the protected cut at b. -/
theorem probability (p : Conditions n t h K B) (hm : m ≤ M*n) (hb : b ≤ n) (W : ℕ) :
    ((crowded m n h K W b).card:ℝ) ≤ (n:ℝ)^m * loss K B M := by
  let C := crowded m n h K W b
  let G := {a : Fin m → Fin n // Flux.Good a (fun i => i.val / h) K}
  let f : G → ↥(univ \ C) := fun a =>
    ⟨fun i => move hb (a.val i),mem_sdiff.mpr ⟨mem_univ _,avoid hb a.property⟩⟩
  have hi : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    funext i
    exact move_inj hb (congrFun (congrArg Subtype.val e) i)
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_finsetCard,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
  have hle : C.card ≤ n^m := by simpa using card_le_univ C
  have htot : (Nat.card G:ℝ) + C.card ≤ (n:ℝ)^m := by
    exact_mod_cast (show Nat.card G + C.card ≤ n^m by omega)
  obtain ⟨E,ok,sz⟩ := many p
  have len : m ≤ ((m+h-1)/h)*h := by
    have hh := p.block
    have := Nat.lt_div_mul_add (a:=m+h-1) hh
    omega
  have good : (n:ℝ)^m ≤ (Nat.card G:ℝ)*Real.exp (cost K B)^M :=
    Rates.lower_rate p.room p.fits len (blocks p hm)
      (Rates.pad_lower sz (good_product p.block E ok))
  have hgood := (div_le_iff₀ (by positivity : 0 < Real.exp (cost K B)^M)).mpr good
  change (C.card:ℝ) ≤ (n:ℝ)^m * (1 - 1 / Real.exp (cost K B)^M)
  rw [mul_sub,mul_one,← mul_div_assoc,mul_one]
  linarith

end Screen
