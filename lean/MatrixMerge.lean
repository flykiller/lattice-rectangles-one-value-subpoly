import CutJoin
import Circuit

/- Split both boundary tables into external and common words. The matrix
   circuit applies to these three actual sets of wire assignments. -/
namespace Rectangles.Grid.BitGraph
open Finset Fast
open scoped Classical
noncomputable section

variable {n : ℕ} (g : BitGraph n) (A B : Finset (Fin n))

abbrev Side := {e : g.E // g.border A e ∧ ¬ g.common A B e} → Bool

def outer (x : g.E → Bool) : g.Side A B := fun e => x e.val

def splice (z : g.Side A B) (j : g.Crossing A B) : g.E → Bool :=
  fun e => if h : g.common A B e then j ⟨e,h⟩
    else if h' : g.border A e then z ⟨e,h',h⟩ else false

def flip (z : g.Crossing A B) : g.Crossing B A :=
  fun e => z ⟨e.val,e.property.symm⟩

theorem splice_at (x : g.E → Bool) (z : g.Crossing A B) (e : g.E) (h : g.border A e) :
    g.splice A B (g.outer A B x) z e = g.bridge A B x z e := by
  by_cases hc : g.common A B e
  · rw [splice,bridge,dite_eq_left hc,dite_eq_left hc]
  · rw [splice,bridge,dite_eq_right hc,dite_eq_right hc,dite_eq_left h]
    rfl

theorem flipped (x : g.E → Bool) (z : g.Crossing A B) :
    g.bridge B A x (g.flip A B z) = g.bridge A B x z := by
  funext e
  by_cases hc : g.common A B e
  · rw [bridge,bridge,dite_eq_left hc,dite_eq_left (show g.common B A e from And.symm hc)]
    rfl
  · rw [bridge,bridge,dite_eq_right hc,dite_eq_right
      (show ¬ g.common B A e from fun h => hc (And.symm h))]

abbrev ProductCircuit := Circuit (g.Side A B) (g.Crossing A B) (g.Side B A)
abbrev Data := (g.E → Bool) → ℚ

def matJoin (p : g.ProductCircuit A B) (left right : g.Data) : g.Data :=
  let m := p.run (fun i j => left (g.splice A B i j))
    (fun j k => right (g.splice B A k (g.flip A B j)))
  fun x => m (g.outer A B x) (g.outer B A x)

theorem matJoin_ok (h : Disjoint A B) (p : g.ProductCircuit A B) :
    g.matJoin A B p (g.tableOn A) (g.tableOn B) = g.tableOn (A ∪ B) := by
  funext x
  rw [g.join_value A B h]
  simp only [matJoin,Circuit.run_ok,ordinary]
  refine sum_congr rfl fun z _ => congrArg₂ (· * ·) ?_ ?_
  · exact g.tableOn_ext _ _ _ (g.splice_at A B x z)
  · rw [← g.flipped A B x z]
    exact g.tableOn_ext _ _ _ (g.splice_at B A x _)

#print axioms flipped
#print axioms matJoin_ok
end
end Rectangles.Grid.BitGraph
