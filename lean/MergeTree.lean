import MatrixMerge

/- Any binary order is allowed. The type requires disjoint children.
   A leaf sums just the loop bits at its vertex. -/
namespace Rectangles.Grid.BitGraph
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (g : BitGraph n)

inductive MergeTree : Finset (Fin n) → Type 1 where
  | empty : MergeTree ∅
  | single (i : Fin n) : MergeTree {i}
  | node {A B : Finset (Fin n)} (sep : Disjoint A B)
      (circuit : g.ProductCircuit A B) (left : MergeTree A) (right : MergeTree B) :
      MergeTree (A ∪ B)

namespace MergeTree
variable {g}

def run {S : Finset (Fin n)} : g.MergeTree S → g.Data
  | .empty => g.tableOn ∅
  | .single i => g.tableOn {i}
  | .node _ p a b => g.matJoin _ _ p a.run b.run

theorem run_exact {S : Finset (Fin n)} (p : g.MergeTree S) :
    p.run = g.tableOn S := by
  induction p with
  | empty => rfl
  | single => rfl
  | node h c _ _ ih₁ ih₂ =>
    rw [run,ih₁,ih₂,g.matJoin_ok _ _ h]

def solve (p : g.MergeTree univ) := p.run (fun _ => false)

theorem solve_exact (p : g.MergeTree univ) : p.solve = g.value := by
  rw [solve,run_exact,root_value]

theorem exists_order (s : Finset (Fin n)) : Nonempty (g.MergeTree s) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.empty⟩
  | @insert i s hi ih =>
    rw [← singleton_union]
    exact ⟨.node (disjoint_singleton_left.mpr hi) (.plain _ _ _) (.single i) ih.some⟩

#print axioms run_exact
#print axioms solve_exact
#print axioms exists_order
end MergeTree
end
end Rectangles.Grid.BitGraph
