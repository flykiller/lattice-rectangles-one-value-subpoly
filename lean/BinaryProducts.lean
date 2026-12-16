import BinaryMerge

namespace Rectangles.Grid.Cube.Drawing
open Finset Fast
open scoped Classical
noncomputable section

variable {n m : ℕ} {g : BitGraph n} {A B : Finset (Fin n)} {W P : ℕ}

def allowance (b : SquareBlock m) (W P : ℕ) := (8+W*(6*b.rank+9))*P

def Bound (b : SquareBlock m) (W P : ℕ) : Prop :=
  2^((9*m+4)*W+12*m*b.h) ≤ P^(4*m)

theorem inner_le (b : SquareBlock m) (hm : 0 < m) (hp : Bound b W P) :
    2^(2*W) ≤ P := by
  apply (Nat.pow_le_pow_iff_left (by positivity : 4*m ≠ 0)).mp
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2*W*(4*m) ≤ (9*m+4)*W+12*m*b.h by nlinarith)).trans hp

theorem square_merge (b : SquareBlock m) (hm : 0 < m) (hp : Bound b W P)
    (hs : Shape g A B W) :
    ∃ (c : g.ProductCircuit A B) (p a : ℕ), Counts c p a ∧ a ≤ allowance b W P := by
  let w := max (outerBits g A B) (max (innerBits g A B) (outerBits g B A))
  have hw : w ≤ W := max_le hs.2.1 (max_le hs.1 hs.2.2)
  have hi : Fintype.card (g.Side A B) ≤ 2^w := by
    rw [side_size]
    exact Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  have hj : Fintype.card (g.Crossing A B) ≤ 2^w := by
    rw [crossing_size]
    exact Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans (le_max_right _ _))
  have hk : Fintype.card (g.Side B A) ≤ 2^w := by
    rw [side_size]
    exact Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨c,p,a,_,hc,h1,h2⟩ := b.padded_plan w hi hj hk
  have he : p ≤ P := by
    apply (Nat.pow_le_pow_iff_left (by positivity : 4*m ≠ 0)).mp
    exact h1.trans ((Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _)).trans hp)
  exact ⟨c,p,a,hc,h2.trans (Nat.mul_le_mul (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ hw) _) he)⟩

theorem dot_merge (b : SquareBlock m) (hm : 0 < m) (hp : Bound b W P)
    (hs : Disjoint A B) (hu : A ∪ B = univ) (ha : boundary g A ≤ 2*W) :
    ∃ p a, Counts (.plain (g.Side A B) (g.Crossing A B) (g.Side B A)) p a ∧
        a ≤ allowance b W P := by
  refine ⟨_,_,Counts.plain _ _ _,?_⟩
  have ht := (boundary_inner g A B).trans ha
  have hv : B ∪ A = univ := (union_comm _ _).trans hu
  rw [side_size,side_size,crossing_size,no_output hs hu,no_output hs.symm hv,
    pow_zero,one_mul,mul_one]
  exact Nat.mul_le_mul (by omega)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans (inner_le b hm hp))

/-- The arithmetic tree contains the exact circuits whose work is charged.
    The two indices count non-leaf nodes and their total scalar work. -/
inductive TreeWork {n : ℕ} {g : BitGraph n} :
    {S : Finset (Fin n)} → g.MergeTree S → ℕ → ℕ → Prop where
  | leaf (v : Fin n) : TreeWork (.single v) 0 0
  | join {A B : Finset (Fin n)} (hs : Disjoint A B)
      {c : g.ProductCircuit A B} {x : g.MergeTree A} {y : g.MergeTree B}
      {p a l k u v : ℕ} (hc : Counts c p a) (hx : TreeWork x l u) (hy : TreeWork y k v) :
      TreeWork (.node hs c x y) (l+k+1) (u+v+a)

#print axioms inner_le
#print axioms square_merge
#print axioms dot_merge
end
end Rectangles.Grid.Cube.Drawing
