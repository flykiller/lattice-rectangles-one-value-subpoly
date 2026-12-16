import Wiring

/- An identity certificate has arbitrary rational matrices, one matrix at
   each vertex on each page. The only test is pointwise on the independent
   endpoint words, without knowledge of the subsequent vertex tables. -/
namespace Rectangles.Grid
open Finset
open scoped Classical
noncomputable section

structure Transfer {n : ℕ} (d : Wiring n) where
  A : Type
  [fa : Fintype A]
  supply : A → Wiring n
  scale : ℚ
  mat : (p : A) → (i : Fin n) → d.View i → (supply p).View i → ℚ

attribute [instance] Transfer.fa

namespace Transfer
variable {n : ℕ} {d : Wiring n} (f : Transfer d)

def weights (x : d.Row) (p : f.A) (z : (f.supply p).E → Bool) : ℚ :=
  ∏ i, f.mat p i (x i) ((f.supply p).observe z i)

def expands (x : d.Row) := ∑ p, ∑ z, f.weights x p z

def checked : Prop := f.scale ≠ 0 ∧ ∀ x, f.expands x = f.scale * d.entry x

def rowSum (p : f.A) (v : ∀ i, d.View i → ℚ) (i : Fin n)
    (z : (f.supply p).E → Bool) : ℚ :=
  ∑ x, f.mat p i x ((f.supply p).observe z i) * v i x

def graph (p : f.A) (v : ∀ i, d.View i → ℚ) : BitGraph n where
  E := (f.supply p).E
  src := (f.supply p).src
  dst := (f.supply p).dst
  table := f.rowSum p v
  own i z y h := by
    have he : (f.supply p).observe z i = (f.supply p).observe y i :=
      funext fun e => h e.val e.property
    simp only [rowSum,he]

theorem expand_graph (v : ∀ i, d.View i → ℚ) :
    ∑ p, (f.graph p v).value =
    ∑ x : d.Row, f.expands x * ∏ i, v i (x i) := by
  simp only [BitGraph.sum_table,graph,rowSum,Fintype.prod_sum,prod_mul_distrib]
  simp only [expands,weights,sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def applyTo (g : BitGraph n) (t : Transfer g.wires) (solver : BitGraph n → ℚ) : ℚ :=
  (∑ p, solver (t.graph p g.atView)) / t.scale

theorem applyTo_exact (g : BitGraph n) (t : Transfer g.wires)
    (solver : BitGraph n → ℚ) (ht : t.checked) (hs : ∀ x, solver x = x.value) :
    applyTo g t solver = g.value := by
  simp only [applyTo,hs,t.expand_graph,ht.2,mul_assoc,← mul_sum,g.basis_sum]
  exact mul_div_cancel_left₀ _ ht.1

#print axioms expand_graph
#print axioms applyTo_exact
end Transfer
end
end Rectangles.Grid
