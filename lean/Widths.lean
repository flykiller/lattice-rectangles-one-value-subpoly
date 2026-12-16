import BitGraph

namespace Rectangles.Grid.BitGraph
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (g : BitGraph n)

/-- Both directions of a wire belong to one undirected bundle. -/
def width (i j : Fin n) : ℕ :=
  (univ.filter fun e => (g.src e = i ∧ g.dst e = j) ∨ (g.src e = j ∧ g.dst e = i)).card

theorem swap_width (i j : Fin n) : g.width i j = g.width j i := by
  unfold width
  simp only [or_comm]

def energy : ℕ := ∑ i, ∑ j, if i<j then g.width i j ^ 2 else 0
def degree (i : Fin n) : ℕ := ∑ j, if i=j then 0 else g.width i j

#print axioms swap_width
end
end Rectangles.Grid.BitGraph
