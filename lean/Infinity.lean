import Coordinate

namespace Rectangles.Grid
open Finset Polynomial
noncomputable section

variable {N k : ℕ}

theorem coeff_infty (x y : List ℕ) (t s : Bag (Fin N))
    (ht : mass size t = k) (hs : mass size s = k)
    (h : height energy x + height energy y + 2*k ≤ N) (r : ℕ) :
    (four N x y t s).coeff r =
    ∑ b ∈ cube (Fin N) N, flow x b s * flow y t b / fac b *
      coord (height energy x+height energy y) (r+mass size b) (2*k) := by
  have hb : budget x y t s = height energy x + height energy y + 2*k := by
    unfold budget
    omega
  by_cases hr : r ≤ budget x y t s
  · rw [four_reflect x y t s hr, hb, coeff_zero y x t s (by omega) (by omega),mul_sum]
    apply sum_congr rfl
    intro b _
    rw [add_comm (height energy y) (height energy x),
      mul_comm (flow y _ _) (flow x _ _),mul_left_comm _ (_ / _),coord_turn (by omega)]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (four_degree x y t s)
        (lt_of_not_ge hr))]
    symm
    apply sum_eq_zero
    intro b _
    rw [coord_vanish (Or.inr (by omega)),mul_zero]

/-- Every part of an intermediate partition has size at most N. -/
def window (N d r : ℕ) : Finset (Bag (Fin N)) :=
  (cube (Fin N) N).filter (fun b => mass size b ≤ r ∧ r ≤ mass size b + d)

theorem in_window {r d : ℕ} (h : r ≤ N) {b : Bag (Fin N)} :
    b ∈ window N d r ↔ mass size b ≤ r ∧ r ≤ mass size b + d := by
  rw [window,mem_filter]
  exact ⟨And.right,fun hh => ⟨mem_cube.mpr (fun i => (le_mass b i).trans (hh.1.trans h)),hh⟩⟩

#print axioms coeff_infty
end
end Rectangles.Grid
