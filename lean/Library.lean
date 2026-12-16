import MergeTree
import Batch

/- At a terminal graph the caller may try any finite list of proposed
   templates. None of the matrices has to be trusted. The guard checks
   coefficients for one copy, before padding and taking products. -/
namespace Rectangles.Grid
open Finset
open scoped Classical
noncomputable section

structure Template {n : ℕ} (g : BitGraph n) where
  demand : Wiring n
  identity : Transfer demand
  slots : Slots g.wires demand

namespace Template
variable {n : ℕ} {g : BitGraph n} (p : Template g)

def execute (order : ∀ a : BitGraph n, a.MergeTree univ) : ℚ :=
  Transfer.applyTo g (p.slots.batch p.identity) (fun a => (order a).solve)

theorem execute_ok (order : ∀ a : BitGraph n, a.MergeTree univ) (h : p.identity.checked) :
    p.execute order = g.value :=
  Transfer.applyTo_exact _ _ _ (p.slots.batch_checked _ h)
    (fun a => (order a).solve_exact)

def first (g : BitGraph n) (order : ∀ a : BitGraph n, a.MergeTree univ) :
    List (Template g) → ℚ
  | [] => (order g).solve
  | x :: xs => if x.identity.checked then x.execute order else first g order xs

theorem first_exact (g : BitGraph n) (order : ∀ a : BitGraph n, a.MergeTree univ)
    (xs : List (Template g)) : first g order xs = g.value := by
  induction xs with
  | nil => exact (order g).solve_exact
  | cons p ps ih =>
    rw [first]
    split
    next ht => exact p.execute_ok order ht
    exact ih

#print axioms execute_ok
#print axioms first_exact
end Template

structure Library where
  candidates : (n : ℕ) → (g : BitGraph n) → List (Template g)
  order : (n : ℕ) → (g : BitGraph n) → g.MergeTree univ

def Library.apply (lib : Library) (n : ℕ) (g : BitGraph n) : ℚ :=
  Template.first g (lib.order n) (lib.candidates n g)

theorem Library.apply_ok (lib : Library) (n : ℕ) (g : BitGraph n) :
    lib.apply n g = g.value := Template.first_exact g _ _

def school : Library where
  candidates _ _ := []
  order _ _ := (BitGraph.MergeTree.exists_order _).some

#print axioms Library.apply_ok
end
end Rectangles.Grid
