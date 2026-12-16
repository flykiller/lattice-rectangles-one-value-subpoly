import Dressing
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace Rectangles.Grid
open Finset Polynomial
noncomputable section

theorem dress_congr (x : List ℕ) {f g : List ℕ → ℚ}
    (h : ∀ u, height energy u ≤ height energy x → f u = g u) : dress x f = dress x g := by
  induction x generalizing f g with
  | nil => exact h [] le_rfl
  | cons m x ih =>
    rw [dress,dress]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    refine congrArg (wt m i * ·) (ih ?_)
    intro p hp
    apply h
    rw [height_cons,height_cons,energy,energy]
    omega

theorem dress_sum {A : Type} (x : List ℕ) (s : Finset A) (f : A → List ℕ → ℚ) :
    (∑ i ∈ s, dress x (f i)) = dress x (fun p => ∑ i ∈ s, f i p) := by
  have hh : (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, f i := by
    funext p
    rw [Finset.sum_apply]
  rw [hh]
  exact (map_sum (dressMap x) f s).symm

variable {N h k : ℕ}

def component (x y : List ℕ) (t s : Bag (Fin N)) (r : ℕ) :=
  dress x (fun p => (four N p y t s).coeff r)

theorem sum_component (x y : List ℕ) (t s : Bag (Fin N))
    (hx : height energy x = h) (hy : height energy y = h)
    (ht : mass size t = k) (hs : mass size s = k) :
    (∑ r ∈ range (2*(h+k)+1), component x y t s r) =
    (if x.Perm y then (multiplicity x:ℚ) else 0) * vacuum t s := by
  unfold component
  rw [dress_sum x _ (fun r p => (four N p y t s).coeff r)]
  rw [← diagonal x y (by omega),mul_comm _ (vacuum t s),← dress_mul]
  apply dress_congr
  intro p hp
  have hd := four_degree p y t s
  unfold budget at hd
  have he := eval_eq_sum_range'
    (show (four N p y t s).natDegree < 2*(h+k)+1 by omega) 1
  simpa only [one_pow,mul_one,four_one,mul_comm (vacuum _ _)] using he.symm

def normalizedPiece (x y : List ℕ) (t s : Bag (Fin N)) (r : ℕ) :=
  component x y t s r / ((multiplicity x:ℚ) * fac t)

theorem unit_value (x y : List ℕ) (t s : Bag (Fin N))
    (hx : height energy x = h) (hy : height energy y = h)
    (ht : mass size t = k) (hs : mass size s = k) :
    (∑ r ∈ range (2*(h+k)+1), normalizedPiece x y t s r) =
    if x.Perm y ∧ t=s then 1 else 0 := by
  unfold normalizedPiece
  simp only [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,sum_component x y t s hx hy ht hs,vacuum]
  have hp : (0:ℚ) < multiplicity x := by exact_mod_cast multiplicity_pos x
  have ht' := fac_pos t
  split_ifs with h₁ h₂ h₃ <;> first | exact div_self (by positivity) | simp_all

#print axioms unit_value
end
end Rectangles.Grid
