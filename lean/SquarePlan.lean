import SquareCost

namespace Rectangles.Grid.Fast.SquareBlock
noncomputable section

variable {m : ℕ} (b : SquareBlock m)

lemma products_step (d u : ℕ) :
    b.products (d+1) u = b.rank * b.products d u := by
  rw [products,products,pow_succ]
  ring

lemma work_step (d u a : ℕ) (ha : a ≤ b.factor d * b.products d u) :
    b.rank*a + (2*b.rank+1)*(3*2^(2*b.repeatSize (d+1) u)) +
    2*(3*2^(2*b.repeatSize (d+1) u)) ≤ b.factor (d+1) * b.products (d+1) u := by
  have hh := b.products_lower (d+1) u
  calc
    _ = b.rank*a + (6*b.rank+9)*2^(2*b.repeatSize (d+1) u) := by ring
    _ ≤ b.rank*(b.factor d*b.products d u)+(6*b.rank+9)*b.products (d+1) u :=
      Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hh)
    _ = _ := by rw [products_step]; unfold factor; ring

/-- A square with d levels of fast multiplication and residual side 2^u. -/
theorem square_plan (d u : ℕ) :
    ∃ (c : Square (b.repeatSize d u)) (a : ℕ), Counts c (b.products d u) a ∧
       a ≤ b.factor d * b.products d u := by
  induction d with
  | zero =>
    have he : b.products 0 u = Fintype.card (Side u) * Fintype.card (Side u) *
        Fintype.card (Side u) := by
      rw [products,pow_zero,one_mul,side_card,pow_mul']
      ring
    rw [he,show b.repeatSize 0 u = u by simp [repeatSize]]
    exact ⟨_,_,Counts.plain (Side u) (Side u) (Side u),by simp [factor]⟩
  | succ d ih =>
    obtain ⟨c,a,hc,ha⟩ := ih
    let r := Fintype.equivOfCardEq (b.next_card b.left d u)
    let s := Fintype.equivOfCardEq (b.next_card b.middle d u)
    let t := Fintype.equivOfCardEq (b.next_card b.right d u)
    have h := Counts.rename r s t (Counts.block b.b hc)
    rw [products_step]
    refine ⟨_,_,h,?_⟩
    rw [b.next_area,← b.products_step d u]
    exact b.work_step d u a ha

/-- The ceiling on the square dimension is shared by the input, inner
    and output indices. The test on the rank contains no real arithmetic. -/
theorem padded_plan {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (w : ℕ)
    (hi : Fintype.card I ≤ 2^w) (hj : Fintype.card J ≤ 2^w)
    (hk : Fintype.card K ≤ 2^w) :
    ∃ (c : Circuit I J K) (p a : ℕ),
      c.run = ordinary ∧ Counts c p a ∧
      p^(4*m) ≤ 2^((9*m+4)*w+12*m*b.h) ∧
      a ≤ (8+w*(6*b.rank+9))*p := by
  let d := w/b.h
  let u := w%b.h
  have hw : b.repeatSize d u = w := by
    rw [repeatSize,Nat.add_comm]
    exact Nat.mod_add_div w b.h
  have hs : Fintype.card (Side (b.repeatSize d u)) = 2^w := by rw [side_card,hw]
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (hi.trans_eq hs.symm)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (hj.trans_eq hs.symm)
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le (hk.trans_eq hs.symm)
  obtain ⟨c,a,hc,ha⟩ := b.square_plan d u
  refine ⟨_,_,_,Circuit.run_ok _,Counts.pad r s t hc,?_,?_⟩
  · have hh := b.products_upper d u (Nat.mod_lt _ b.positive)
    rwa [hw] at hh
  · rw [side_area]
    have hl := b.products_lower d u
    calc
      _ ≤ b.factor d*b.products d u + 2*(3*b.products d u) :=
        Nat.add_le_add ha (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))
      _ = (8+d*(6*b.rank+9))*b.products d u := by unfold factor; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)) _)

#print axioms square_plan
#print axioms padded_plan
end
end Rectangles.Grid.Fast.SquareBlock
