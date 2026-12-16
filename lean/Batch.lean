import Slots
import Transfer

/- Tensor powers of a checked identity. Every copy has its own vertex
   permutation, and all supply wires are joined into a single graph. -/
namespace Rectangles.Grid.Slots
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {a d : Wiring n} (s : Slots a d) (f : Transfer d)

abbrev Choice := s.J → f.A
abbrev Bits (p : s.Choice f) := Σ j : s.J, (f.supply (p j)).E

def child (p : s.Choice f) : Wiring n where
  E := s.Bits f p
  src e := s.perm e.1 ((f.supply (p e.1)).src e.2)
  dst e := s.perm e.1 ((f.supply (p e.1)).dst e.2)

def chunks (p : s.Choice f) :
    (s.Bits f p → Bool) ≃ ((j : s.J) → (f.supply (p j)).E → Bool) where
  toFun z j e := z ⟨j,e⟩
  invFun x e := x e.1 e.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem child_at (p : s.Choice f) (i : Fin n) (j : s.J)
    (e : (f.supply (p j)).Pin ((s.perm j).symm i)) :
    (s.child f p).here i ⟨j,e.val⟩ := by
  rcases e.property with h | h
  · exact Or.inl ((s.perm j).symm_apply_eq.mp h)
  · exact Or.inr ((s.perm j).symm_apply_eq.mp h)

def batch : Transfer a where
  A := s.Choice f
  supply := s.child f
  scale := f.scale ^ Fintype.card s.J
  mat p i x y :=
    ∏ j, f.mat (p j) ((s.perm j).symm i)
      (fun e => s.bit (a.extend i x) j e.val)
      (fun e => y ⟨⟨j,e.val⟩,s.child_at f p i j e⟩)

theorem weight_factor (x : a.Row) (p : s.Choice f) (z : s.Bits f p → Bool) :
    (s.batch f).weights x p z =
      ∏ j, f.weights (s.row x j) (p j) (s.chunks f p z j) := by
  simp only [Transfer.weights,batch]
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  rw [← (s.perm j).symm.prod_comp
    (fun i => f.mat (p j) i (s.row x j i)
      ((f.supply (p j)).observe (s.chunks f p z j) i))]
  apply prod_congr rfl
  intro i _
  exact congrArg (fun b => f.mat (p j) ((s.perm j).symm i)
      (fun e => s.bit b j e.val) ((f.supply (p j)).observe (s.chunks f p z j)
        ((s.perm j).symm i)))
    (congrArg (fun v => a.extend v (x v)) ((s.perm j).apply_symm_apply i).symm)

theorem weights_sum (x : a.Row) (p : s.Choice f) :
    ∑ z, (s.batch f).weights x p z =
      ∏ j, ∑ z, f.weights (s.row x j) (p j) z := by
  rw [Fintype.prod_sum]
  refine Eq.trans (sum_congr rfl fun z _ => s.weight_factor f x p z) ?_
  exact (s.chunks f p).sum_comp (fun y => ∏ j, f.weights (s.row x j) (p j) (y j))

theorem expands_batch (x : a.Row) :
    (s.batch f).expands x = ∏ j, f.expands (s.row x j) := by
  simp only [Transfer.expands]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun p _ => s.weights_sum f x p

theorem batch_checked (h : f.checked) : (s.batch f).checked := by
  refine ⟨pow_ne_zero _ h.1,fun x => ?_⟩
  rw [s.expands_batch]
  simp only [h.2,prod_mul_distrib,s.product_entry,prod_const,card_univ]
  rfl

#print axioms weight_factor
#print axioms expands_batch
#print axioms batch_checked
end
end Rectangles.Grid.Slots
