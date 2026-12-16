import Axis

namespace Rectangles.Grid
open Finset
noncomputable section

namespace Axis
variable {s : Tensor} {w : Spread s} {row : Bool} (r : Axis w row) (i : w.d.Pages)

def feed (g : r.G) (x : w.d.Ports row i × r.Plain) (z : r.Inner g) : r.Inputs i g :=
  r.localArgs i g x.1 (r.unpack (x.2,Function.update r.blank g z))

def child : Tensor where
  V := r.G
  X := w.d.Ports row i × r.Plain
  View g := r.Inner g → r.Inputs i g
  read := r.feed i
  table g v := ∑ z, r.multiply i g (v z)

theorem at_assignment (q : w.d.Ports row i) (p : r.Plain) :
    (r.child i).eval (q,p) =
    ∑ a : ∀ g, r.Inner g, w.factors row i q (r.unpack (p,a)) := by
  change (∏ g, ∑ z : r.Inner g, r.multiply i g (r.feed i g (q,p) z)) = _
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  rw [r.factor]
  apply prod_congr rfl
  intro g _
  unfold feed
  rw [r.same i g p _ a q (by simp)]

theorem child_value : (r.child i).value = w.atPage i := by
  rw [w.by_index row]
  let f : w.d.Ports row i × r.Plain → ℚ := (r.child i).eval
  change (∑ x, f x) = _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro q _
  rw [← r.unpack.sum_comp (w.factors row i q),Fintype.sum_prod_type]
  exact sum_congr rfl fun p _ => r.at_assignment i q p

#print axioms child_value
end Axis

structure Step (s : Tensor) where
  w : Spread s
  axis : (row : Bool) → Axis w row
  choose : w.d.Pages → Bool

namespace Step
variable {s : Tensor} (r : Step s)

def descend (i : r.w.d.Pages) := (r.axis (r.choose i)).child i

def merge (solve : Tensor → ℚ) :=
  (∑ i : r.w.d.Pages, solve (r.descend i)) / r.w.d.scale

theorem merge_value (solve : Tensor → ℚ) (ok : ∀ a, solve a = a.value) :
    r.merge solve = s.value := by
  simp only [merge,descend,ok,Axis.child_value]
  rw [r.w.unroll,mul_comm,mul_div_cancel_right₀ _ (r.w.d.positive.ne')]

#print axioms merge_value
end Step

abbrev Scheduler := ℕ → (s : Tensor) → Option (Step s)

def solve (schedule : Scheduler) : ℕ → Tensor → ℚ
  | 0,s => s.value
  | k+1,s => match schedule k s with
    | none => s.value
    | some a => a.merge (solve schedule k)

theorem solve_exact (schedule : Scheduler) (k : ℕ) (s : Tensor) :
    solve schedule k s = s.value := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [solve]
    split
    · rfl
    · exact Step.merge_value _ _ ih

#print axioms solve_exact
end
end Rectangles.Grid
