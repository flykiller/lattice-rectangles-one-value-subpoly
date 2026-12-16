import SwapKernel

/- Simultaneous crossing identities. A word here is already a chunk.
   The indexing type may be empty, and widths need not be constant. -/
namespace Rectangles.Grid
open Finset
open scoped Classical
noncomputable section

structure Boxes where
  J : Type
  [fj : Fintype J]
  [dj : DecidableEq J]
  A : J → Type
  B : J → Type
  [fa : ∀ j, Fintype (A j)]
  [fb : ∀ j, Fintype (B j)]
  op : ∀ j, SwapKernel (A j) (B j)

attribute [instance] Boxes.fj Boxes.dj Boxes.fa Boxes.fb

namespace Boxes
variable (d : Boxes)

abbrev Side := ∀ j : d.J, d.A j × d.B j
abbrev Pages := ∀ j, Fin (d.op j).count
abbrev Ports (row : Bool) (i : d.Pages) := ∀ j, Fin ((d.op j).rank row (i j))

def scale := ∏ j, (d.op j).scale

theorem positive : 0 < d.scale :=
  prod_pos fun j _ => (d.op j).pos

def part (i : d.Pages) (x y : d.Side) :=
  ∏ j, (d.op j).value (i j) (x j).1 (x j).2 (y j).2 (y j).1

lemma total (x y : d.Side) :
    (∑ i, d.part i x y) = if x=y then d.scale else 0 := by
  let f (j : d.J) (k : Fin (d.op j).count) :=
    (d.op j).value k (x j).1 (x j).2 (y j).2 (y j).1
  have he : (∑ i, d.part i x y) = ∏ j, ∑ k, f j k := by
    rw [Fintype.prod_sum]
    rfl
  rw [he]
  simp only [f,SwapKernel.total,prod_mul_distrib]
  by_cases h : x=y
  · subst y; simp [scale]
  · have hh : ∃ j, ¬ ((x j).1=(y j).1 ∧ (x j).2=(y j).2) := by
      by_contra! hne
      exact h (funext fun j => Prod.ext (hne j).1 (hne j).2)
    obtain ⟨j,hj⟩ := hh
    rw [ite_eq_right h]
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (ite_eq_right hj))

theorem recover (f : d.Side → d.Side → ℚ) :
    (∑ i : d.Pages, ∑ x, ∑ y, f x y * d.part i x y) = d.scale * ∑ x, f x x := by
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp_rw [← mul_sum,d.total]
  simp [mul_ite,mul_comm]

def lhs (row : Bool) (i : d.Pages) (x y : d.Side) (q : d.Ports row i) (j : d.J) :=
  (d.op j).left row (i j) (x j).1 (if row then (x j).2 else (y j).2) (q j)

def rhs (row : Bool) (i : d.Pages) (x y : d.Side) (q : d.Ports row i) (j : d.J) :=
  (d.op j).right row (i j) (if row then (y j).2 else (x j).2) (y j).1 (q j)

theorem separate (row : Bool) (i : d.Pages) (x y : d.Side) :
    d.part i x y =
      ∑ q : d.Ports row i, (∏ j, d.lhs row i x y q j) * ∏ j, d.rhs row i x y q j := by
  unfold part
  simp_rw [SwapKernel.cut _ row,Fintype.prod_sum]
  apply sum_congr rfl
  intro q _
  exact prod_mul_distrib

#print axioms recover
#print axioms separate
end Boxes
end
end Rectangles.Grid
