import Axis

/- A Boolean wire has two owners. The order of the owners is arbitrary.
   Parallel wires are allowed. A vertex cannot observe a wire on which
   it is not an endpoint. -/
namespace Rectangles.Grid
open Finset
open scoped Classical
noncomputable section

structure BitGraph (n : ℕ) where
  E : Type
  [fe : Fintype E]
  [de : DecidableEq E]
  src : E → Fin n
  dst : E → Fin n
  table : Fin n → (E → Bool) → ℚ
  own : ∀ i x y, (∀ e, i=src e ∨ i=dst e → x e = y e) → table i x = table i y

attribute [instance] BitGraph.fe BitGraph.de

namespace BitGraph
variable {n : ℕ} (g : BitGraph n)

def read (i : Fin n) (x : g.E → Bool) : g.E → Bool :=
  fun e => if i=g.src e ∨ i=g.dst e then x e else false

theorem read_ext (i : Fin n) (x y : g.E → Bool)
    (h : ∀ e, i=g.src e ∨ i=g.dst e → x e = y e) : g.read i x = g.read i y := by
  funext e
  unfold read
  split
  next hh => exact h e hh
  rfl

def tensor : Tensor where
  V := Fin n
  X := g.E → Bool
  View _ := g.E → Bool
  read := g.read
  table := g.table

theorem eval (x : g.E → Bool) : g.tensor.eval x = ∏ i, g.table i x := by
  change (∏ i, g.table i (g.read i x)) = _
  apply prod_congr rfl
  intro i _
  exact g.own i _ _ fun e h => ite_eq_left h

abbrev value := g.tensor.value

theorem sum_table : g.value = ∑ x, ∏ i, g.table i x := by
  change (∑ x : g.E → Bool, g.tensor.eval x) = _
  exact sum_congr rfl fun x _ => g.eval x

#print axioms sum_table
end BitGraph

variable {E T : Type}

/-- Move independent bits into buckets indexed by any tag. -/
def buckets (tag : E → T) : (E → Bool) ≃ ((t : T) → At tag t → Bool) where
  toFun x _ e := x e.val
  invFun x e := x (tag e) ⟨e,rfl⟩
  left_inv _ := rfl
  right_inv x := by
    funext t e
    obtain ⟨e,rfl⟩ := e
    rfl

theorem bucket_read (tag : E → T) (x y : (t : T) → At tag t → Bool)
    (e : E) (t : T) (he : tag e = t) (h : x t = y t) :
    (buckets tag).symm x e = (buckets tag).symm y e := by
  subst t
  exact congrFun h _

/-- Different alphabets for every indexed group of bits. -/
def encodeBits (I : Type) (n : I → ℕ) :
    ((Σ i, Fin (n i)) → Bool) ≃ ((i : I) → Fin (2^n i)) :=
  let v (i : I) : (Fin (n i) → Bool) ≃ Fin (2^n i) :=
    Fintype.equivOfCardEq (by simp)
  { toFun := fun x i => v i (fun j => x ⟨i,j⟩)
    invFun := fun x j => (v j.1).symm (x j.1) j.2
    left_inv := by
      intro x
      funext a
      rcases a with ⟨i,j⟩
      exact congrFun ((v i).symm_apply_apply (fun k => x ⟨i,k⟩)) j
    right_inv := by
      intro x
      funext i
      exact (v i).apply_symm_apply (x i) }

theorem encodeBits_at (I : Type) (n : I → ℕ) (x y : (Σ i, Fin (n i)) → Bool)
    (i : I) (h : ∀ j, x ⟨i,j⟩ = y ⟨i,j⟩) :
    encodeBits I n x i = encodeBits I n y i := by
  simp only [encodeBits,Equiv.coe_fn_mk]
  rw [funext h]

#print axioms bucket_read
#print axioms encodeBits_at
end
end Rectangles.Grid
