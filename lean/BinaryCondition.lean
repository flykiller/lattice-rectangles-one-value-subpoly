import BinaryReserve

namespace Rectangles.Grid.Binary
open Finset Cube Fibers
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- At every remaining edge we sum over all unconstrained bits.
    Each original edge is counted at both ends by the normalisation. -/
def packet (f : Fields I) (s : Finset I) (i : I) (v : I → Bool) :=
  mean (fun z => f i z * mark (s.erase i) v z)

theorem conditional (f : Fields I) (s : Finset I) {i : I} (hi : i ∈ s) (v : I → Bool) :
    packet f s i v = given (f i) (s.erase i) v * mass Bool (s.card-1) := by
  rw [← card_erase_of_mem hi,given,div_mul_cancel₀ _ (mass_pos Bool _).ne']
  rfl

theorem packet_sq (f : Fields I) (s : Finset I) {i : I} (hi : i ∈ s) (v : I → Bool) :
    packet f s i v ^ 2 ≤ charge f i * mass Bool (s.card-1) := by
  have hh : mean (fun z => mark (s.erase i) v z ^ 2) ≤ mass Bool (s.card-1) := by
    rw [← card_erase_of_mem hi,← mark_mean (s.erase i) v]
    refine mean_mono fun z => ?_
    have he := mark_bounds (s.erase i) v z
    rw [sq]
    exact mul_le_of_le_one_right he.1 he.2
  exact (mean_sq _ _).trans (mul_le_mul_of_nonneg_left hh (charge_nonneg f i))

omit [Fintype I] in
lemma split_mark (s : Finset I) {i : I} (hi : i ∉ s) (v z : I → Bool) :
    mark (insert i s) (Function.update v i false) z +
    mark (insert i s) (Function.update v i true) z = mark s v z := by
  have he (b) : mark s (Function.update v i b) z = mark s v z := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
  have hs (b) : mark (insert i s) (Function.update v i b) z =
      hit (z i = b) * mark s v z := by
    rw [← he b]
    unfold mark
    rw [prod_insert hi,Function.update_self]
  rw [hs,hs]
  cases z i <;> simp [hit]

lemma forget_one (f : (I → Bool) → ℝ) (s : Finset I) {i : I} (hi : i ∉ s)
    {A : ℝ} (h : ∀ v, given f (insert i s) v ≤ A) : ∀ v, given f s v ≤ A := by
  intro v
  have hb (b) := (div_le_iff₀ (mass_pos Bool _)).mp (h (Function.update v i b))
  have hs := add_le_add (hb false) (hb true)
  rw [← mean_add] at hs
  simp only [← mul_add,split_mark s hi,card_insert_of_notMem hi] at hs
  rw [given,div_le_iff₀ (mass_pos Bool _)]
  rw [mass,pow_succ,Fintype.card_bool] at hs
  rw [mass,Fintype.card_bool]
  push_cast at hs ⊢
  linarith only [hs]

theorem forget (f : (I → Bool) → ℝ) {s t : Finset I} (hst : s ⊆ t) {A : ℝ}
    (h : ∀ v, given f t v ≤ A) : ∀ v, given f s v ≤ A := by
  have aux (u : Finset I) (hd : Disjoint u s) (hu : ∀ v, given f (u ∪ s) v ≤ A) :
      ∀ v, given f s v ≤ A := by
    induction u using Finset.induction_on with
    | empty => simpa using hu
    | @insert i u hi ih =>
      rw [disjoint_insert_left] at hd
      rw [insert_union] at hu
      exact ih hd.2 (forget_one f (u ∪ s) (by simp [hi,hd.1]) hu)
  exact aux (t \ s) sdiff_disjoint (by rw [sdiff_union_of_subset hst]; exact h)

theorem short_packet {f : Fields I} {δ : ℝ} {H s : Finset I} (hH : Reserved f δ H)
    (hs : s ⊆ H) {i : I} (hi : i ∈ s) (v : I → Bool) :
    packet f s i v ≤ (1+2*δ)*mass Bool (s.card-1) := by
  rw [conditional f s hi v]
  exact mul_le_mul_of_nonneg_right
    (forget _ (erase_subset_erase i hs) (hH.2 i (hs hi)).2 v) (mass_pos Bool _).le

#print axioms conditional
#print axioms packet_sq
#print axioms forget
#print axioms short_packet
end
end Rectangles.Grid.Binary
