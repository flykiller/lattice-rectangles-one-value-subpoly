import Boundaries
import Network

/- The implementation loops over histories *before* contraction.
   In particular the row factors in one call may depend on the fixed history. -/
namespace Rectangles.Compact.Boundary
open Finset Rectangles.Subpower Network
noncomputable section

variable {r b : ℕ}

def fixed (n : ℕ) (x : History (r*r)) (z : FourWords r b) :=
  along (2^b) (r*r) (n-1) z.1.1.val z.1.2.val z.2.1.val z.2.2.val start x

def rowTable (n : ℕ) (x : History (r*r)) (s : Wires r b) : ℕ := by
  classical
  exact ∑ z : FourWords r b, if send z = s then fixed n x z else 0

theorem fixed_sum (n : ℕ) (hr : 0 < r) (z : FourWords r b) :
    (∑ x : History (r*r), fixed n x z) = rowWeight n z := by
  unfold fixed
  rw [sum_along _ _ _ _ _ _ _ _ (by positivity)]
  simp [remaining,start,rowWeight]

theorem rowTable_sum (n : ℕ) (hr : 0 < r) (s : Wires r b) :
    (∑ x : History (r*r), rowTable n x s) = rows n s := by
  classical
  unfold rowTable rows
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases h : send z = s <;> simp [h,fixed_sum n hr]

#print axioms rowTable_sum
end
end Rectangles.Compact.Boundary
