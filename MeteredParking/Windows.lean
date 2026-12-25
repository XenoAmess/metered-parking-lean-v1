module

public import MeteredParking.Far
public import MeteredParking.Screen
public import MeteredParking.Pad
public import MeteredParking.Bands
public import MeteredParking.Barrier

@[expose] public section

namespace Windows
open Finset Metered Screen
open scoped Classical

variable {m n s K B M h W J b : ℕ}

lemma up (b : ℕ) : Negative.Up (crowded m n h K W b) (Bands.band n b W) := by
  intro a ha v hv
  obtain ⟨_,j,l,x,hl,hx,hw,excess⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨mem_univ _,j,l,x,hl,hx,hw,excess.trans_le
    (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro i hi
  obtain ⟨hb,h1,h2⟩ := mem_filter.mp hi
  have he := hv i (mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩)
  exact mem_filter.mpr ⟨hb,by rw [he]; exact ⟨h1,h2⟩⟩

private lemma distant (hh : 0 < h) (a : Fin m → Fin n)
    (bad : ¬ Barrier.Clear a h K b) (ng : a ∉ crowded m n h K W b) :
    ∃ j < (m+h-1)/h, a ∈ Pad.lift m h j (Far.bad n h K b W) hh := by
  unfold Barrier.Clear at bad
  push Not at bad
  obtain ⟨j,l,x,hl,hx,he⟩ := bad
  have hw : W ≤ b-l := by
    by_contra! lt
    exact ng (mem_filter.mpr ⟨mem_univ _,j,l,x,hl,hx,by omega,he⟩)
  let S := Flux.demand a (Flux.bucket (fun i => i.val / h) j) l x
  have hv (i) (hi : i ∈ S) : i.val / h = j := (mem_filter.mp (mem_filter.mp hi).1).2
  have hs : S.Nonempty := by
    by_contra! empty
    change _ < _ * S.card at he
    rw [empty,card_empty,mul_zero] at he
    omega
  obtain ⟨i,hi⟩ := hs
  have hj : j < (m+h-1)/h := by
    rw [Nat.lt_div_iff_mul_lt hh]
    have hp := Nat.div_mul_le_self i.val h
    rw [hv i hi] at hp
    omega
  refine ⟨j,hj,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro w hmatch
  refine mem_filter.mpr ⟨mem_univ _,l,x,hl,hx,hw,he.trans_le
    (Nat.mul_le_mul_left _ ?_)⟩
  apply card_le_card_of_injOn (fun r : Fin m => (⟨r.val % h,Nat.mod_lt _ hh⟩ : Fin h))
  · intro r hr
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    dsimp only
    rw [hmatch r (hv r hr)]
    exact (mem_filter.mp hr).2
  · intro r hr u hu e
    have hmod : r.val % h = u.val % h := congrArg Fin.val e
    have h1 := Nat.mod_add_div r.val h
    have h2 := Nat.mod_add_div u.val h
    rw [hv r hr,hmod] at h1
    rw [hv u hu] at h2
    exact Fin.ext (by omega)

private lemma padded (p : Conditions n s h K B) (b : ℕ) (hb : b ≤ n) (W j m : ℕ) :
    ((Pad.lift m h j (Far.bad n h K b W) p.block).card:ℝ) ≤
      (n:ℝ)^m * (ratio K ^ W / (1-ratio K)^2) := by
  have hn : 0 < n := by have := p.room; omega
  have h1 := Pad.bound (m:=m) (j:=j) hn p.block (Far.bad n h K b W)
  have h2 := Far.bound p.pos hn (show (K+3)*h ≤ n from p.demand.trans (Nat.sub_le _ _)) hb W
  apply le_of_mul_le_mul_right _ (pow_pos (Nat.cast_pos (α:=ℝ) |>.mpr hn) h)
  calc
    _ ≤ ((Far.bad n h K b W).card:ℝ) * (n:ℝ)^m := by exact_mod_cast h1
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (n:ℝ)^m)
    _ = _ := by ring

private lemma union_bound {α β : Type} [DecidableEq β] (I : Finset α) (g : α → Finset β)
    {x : ℝ} (hg : ∀ i ∈ I, ((g i).card : ℝ) ≤ x) :
    ((I.biUnion g).card : ℝ) ≤ (I.card : ℝ) * x := by
  have he := (sum_le_sum hg)
  rw [sum_const,nsmul_eq_mul] at he
  refine le_trans ?_ he
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

theorem bound (p : Conditions n s h K B) (hm : m ≤ M*n) (hw : J*W ≤ n) :
    ((univ.filter (fun a : Fin m → Fin n =>
      ∀ j < J, ¬ Barrier.Clear a h K (n-j*W))).card:ℝ) ≤
      (n:ℝ)^m * loss K B M ^ J +
      (n:ℝ)^m * ((J:ℝ) * (↑(8*(K+2+1)*M : ℕ) : ℝ) *
        (ratio K ^ W / (1-ratio K)^2)) := by
  let P := 8*(K+2+1)*M
  let E := crowded m n h K W
  let A := univ.filter fun a : Fin m → Fin n => ∀ j < J, a ∈ E (n-j*W)
  let F (j : ℕ) := (range P).biUnion (fun i =>
    Pad.lift m h i (Far.bad n h K (n-j*W) W) p.block)
  have sub : (univ.filter (fun a : Fin m → Fin n =>
      ∀ j < J, ¬ Barrier.Clear a h K (n-j*W))) ⊆ A ∪ (range J).biUnion F := by
    intro a ha
    by_cases hA : a ∈ A
    · exact mem_union_left _ hA
    have bad : ¬ ∀ j < J, a ∈ E (n-j*W) := fun e => hA (mem_filter.mpr ⟨mem_univ _,e⟩)
    push Not at bad
    obtain ⟨j,hj,hf⟩ := bad
    obtain ⟨i,hi,he⟩ := distant p.block a ((mem_filter.mp ha).2 j hj) hf
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr hj,
      mem_biUnion.mpr ⟨i,mem_range.mpr (hi.trans_le (blocks p hm)),he⟩⟩)
  have hn : 0 < n := by have := p.room; omega
  have small : (A.card:ℝ) ≤ (n:ℝ)^m * loss K B M ^ J :=
    Bands.bound hn hw (nonneg K B M) E (fun b _ => up b) (fun _ hb => probability p hm hb W)
  have large := union_bound (range J) F (fun j _ =>
    union_bound (range P) _ (fun i _ => padded p _ (Nat.sub_le n (j*W)) W i m))
  rw [card_range,card_range] at large
  refine le_trans (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))) ?_
  rw [Nat.cast_add]
  refine add_le_add small (large.trans_eq ?_)
  unfold P
  ring

end Windows
