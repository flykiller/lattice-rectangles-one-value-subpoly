import Boxes

namespace Rectangles.Grid
open Finset
noncomputable section

/-- A finite network. Every vertex reads only its own view of the wiring. -/
structure Tensor where
  V : Type
  X : Type
  [fv : Fintype V]
  [fx : Fintype X]
  View : V → Type
  read : (v : V) → X → View v
  table : (v : V) → View v → ℚ

attribute [instance] Tensor.fv Tensor.fx

def Tensor.eval (s : Tensor) (x : s.X) := ∏ v, s.table v (s.read v x)
def Tensor.value (s : Tensor) := ∑ x, s.eval x

/-- Which end of each split word is supplied to each old vertex?
    The bijection may include splitting, packing and relabelling bits. -/
structure Spread (s : Tensor) where
  d : Boxes
  P : Type
  [fp : Fintype P]
  join : (P × d.Side) ≃ s.X
  pick : s.V → d.J → Bool × Bool

attribute [instance] Spread.fp

namespace Spread
variable {s : Tensor} (w : Spread s)

abbrev Open := w.P × w.d.Side × w.d.Side

def wire (v : s.V) (a : w.Open) : w.d.Side :=
  fun j => (if (w.pick v j).1 then (a.2.1 j).1 else (a.2.2 j).1,
            if (w.pick v j).2 then (a.2.1 j).2 else (a.2.2 j).2)

def old (v : s.V) (a : w.Open) :=
  s.read v (w.join (a.1,w.wire v a))

def opened (a : w.Open) := ∏ v, s.table v (w.old v a)

lemma diagonal (p : w.P) (x : w.d.Side) :
    w.opened (p,x,x) = s.eval (w.join (p,x)) := by
  have he (v : s.V) : w.wire v (p,x,x) = x := by
    funext j
    simp [wire]
  simp only [opened,Tensor.eval,old,he]

def atPage (i : w.d.Pages) :=
  ∑ a : w.Open, w.opened a * w.d.part i a.2.1 a.2.2

theorem unroll :
    (∑ i, w.atPage i) = w.d.scale * s.value := by
  unfold atPage Tensor.value
  rw [← w.join.sum_comp s.eval,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p _
  have hh := w.d.recover (fun x y => w.opened (p,x,y))
  simpa only [diagonal] using hh

def factors (row : Bool) (i : w.d.Pages) (q : w.d.Ports row i) (a : w.Open) :=
  w.opened a * ((∏ j, w.d.lhs row i a.2.1 a.2.2 q j) *
    ∏ j, w.d.rhs row i a.2.1 a.2.2 q j)

theorem by_index (row : Bool) (i : w.d.Pages) :
    w.atPage i = ∑ q, ∑ a, w.factors row i q a := by
  rw [atPage,sum_comm (s := (univ : Finset (w.d.Ports row i)))]
  apply sum_congr rfl
  intro a _
  rw [w.d.separate row,mul_sum]
  rfl

#print axioms unroll
#print axioms by_index
end Spread
end
end Rectangles.Grid
