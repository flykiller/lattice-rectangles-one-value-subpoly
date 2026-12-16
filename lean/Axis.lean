import Spread

/- A routing has only index maps, an assignment bijection and locality
   of reads. No equalities between numerical network values are assumed. -/
namespace Rectangles.Grid
open Finset
noncomputable section

abbrev At {I G : Type} (p : I → G) (g : G) := {i : I // p i = g}

theorem partition_product {I G : Type} [Fintype I] [Fintype G] [DecidableEq G]
    (p : I → G) (f : I → ℚ) :
    ∏ i, f i = ∏ g, ∏ i : At p g, f i.val := by
  rw [← Finset.prod_fiberwise univ p f]
  exact prod_congr rfl fun g _ => prod_subtype _ (fun i => by simp) f

variable {s : Tensor} (w : Spread s) (row : Bool)

def Spread.firstEnd (a : w.Open) (j : w.d.J) : w.d.A j × w.d.B j :=
  ((a.2.1 j).1, if row then (a.2.1 j).2 else (a.2.2 j).2)

def Spread.secondEnd (a : w.Open) (j : w.d.J) : w.d.B j × w.d.A j :=
  (if row then (a.2.2 j).2 else (a.2.1 j).2,(a.2.2 j).1)

structure Axis where
  G : Type
  [fg : Fintype G]
  [dg : DecidableEq G]
  group : s.V → G
  src : w.d.J → G
  dst : w.d.J → G
  Plain : Type
  [fp : Fintype Plain]
  Inner : G → Type
  [fi : ∀ g, Fintype (Inner g)]
  blank : ∀ g, Inner g
  unpack : (Plain × ((g : G) → Inner g)) ≃ w.Open
  old_at : ∀ v p (a b : ∀ g, Inner g), a (group v) = b (group v) →
    w.old v (unpack (p,a)) = w.old v (unpack (p,b))
  first_at : ∀ j p (a b : ∀ g, Inner g), a (src j) = b (src j) →
    w.firstEnd row (unpack (p,a)) j = w.firstEnd row (unpack (p,b)) j
  second_at : ∀ j p (a b : ∀ g, Inner g), a (dst j) = b (dst j) →
    w.secondEnd row (unpack (p,a)) j = w.secondEnd row (unpack (p,b)) j

attribute [instance] Axis.fg Axis.dg Axis.fp Axis.fi

namespace Axis
variable {w : Spread s} {row : Bool} (r : Axis w row) (i : w.d.Pages)

abbrev Inputs (g : r.G) :=
  ((v : At r.group g) → s.View v.val) ×
  ((j : At r.src g) → (w.d.A j.val × w.d.B j.val) ×
      Fin ((w.d.op j.val).rank row (i j.val))) ×
  ((j : At r.dst g) → (w.d.B j.val × w.d.A j.val) ×
      Fin ((w.d.op j.val).rank row (i j.val)))

def localArgs (g : r.G) (q : w.d.Ports row i) (a : w.Open) : r.Inputs i g :=
  (fun v => w.old v.val a,
   fun j => (w.firstEnd row a j.val,q j.val),
   fun j => (w.secondEnd row a j.val,q j.val))

def multiply (g : r.G) (v : r.Inputs i g) :=
  (∏ x, s.table x.val (v.1 x)) * (
   (∏ j, (w.d.op j.val).left row (i j.val) (v.2.1 j).1.1 (v.2.1 j).1.2 (v.2.1 j).2) *
    ∏ j, (w.d.op j.val).right row (i j.val) (v.2.2 j).1.1 (v.2.2 j).1.2 (v.2.2 j).2)

theorem factor (q : w.d.Ports row i) (a : w.Open) :
    w.factors row i q a = ∏ g, r.multiply i g (r.localArgs i g q a) := by
  rw [Spread.factors,Spread.opened,partition_product r.group,
     partition_product r.src (w.d.lhs row i a.2.1 a.2.2 q),
     partition_product r.dst (w.d.rhs row i a.2.1 a.2.2 q)]
  simp only [multiply,prod_mul_distrib]
  rfl

theorem same (g : r.G) (p : r.Plain) (a b : ∀ z, r.Inner z) (q : w.d.Ports row i)
    (h : a g = b g) :
    r.localArgs i g q (r.unpack (p,a)) = r.localArgs i g q (r.unpack (p,b)) := by
  refine Prod.ext (funext fun v => r.old_at v.val p a b ?_) ?_
  · rw [v.property]; exact h
  refine Prod.ext (funext fun j => Prod.ext (r.first_at j.val p a b ?_) rfl)
    (funext fun j => Prod.ext (r.second_at j.val p a b ?_) rfl)
  · rw [j.property]; exact h
  · rw [j.property]; exact h

#print axioms factor
end Axis
end
end Rectangles.Grid
