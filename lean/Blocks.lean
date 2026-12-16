import Matrices

/- The search for a square block uses formal identities with integer coefficients.
   A certificate is checked entry by entry on the elementary matrix units.
   This suffices even when each entry is itself a rectangular block. -/
namespace Rectangles.Grid.Fast
noncomputable section
open Finset

structure Certificate where
  I : Type
  J : Type
  K : Type
  R : Type
  [fi : Fintype I]
  [fj : Fintype J]
  [fk : Fintype K]
  [fr : Fintype R]
  [di : DecidableEq I]
  [dj : DecidableEq J]
  [dk : DecidableEq K]
  scale : ℤ
  positive : 0 < scale
  left : R → I → J → ℤ
  right : R → J → K → ℤ
  out : R → I → K → ℤ
  basis : ∀ a b i j s k,
    ∑ r, left r i j * right r s k * out r a b =
      if k=b then (if s=j then (if i=a then scale else 0) else 0) else 0

attribute [instance] Certificate.fi Certificate.fj Certificate.fk Certificate.fr
  Certificate.di Certificate.dj Certificate.dk

namespace Certificate
variable (p : Certificate)

theorem scalar (x : Mat p.I p.J) (y : Mat p.J p.K) (a : p.I) (b : p.K) :
    (∑ r, (∑ i, ∑ j, p.left r i j * x i j) *
       (∑ s, ∑ k, p.right r s k * y s k) * p.out r a b) =
    (p.scale : ℚ) * ordinary x y a b := by
  let f (i : p.I) (j s : p.J) (k : p.K) (r : p.R) : ℚ :=
    ((p.left r i j * p.right r s k * p.out r a b : ℤ):ℚ) * x i j * y s k
  calc
    _ = ∑ r, ∑ i, ∑ j, ∑ s, ∑ k, f i j s k r := by
      simp only [sum_mul]
      simp only [mul_sum]
      simp only [sum_mul]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro k _
      dsimp [f]
      push_cast
      ring
    _ = ∑ i, ∑ j, ∑ s, ∑ k, ∑ r, f i j s k r := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      exact sum_congr rfl (fun s _ => sum_comm)
    _ = _ := by
      simp only [f,← sum_mul,← Int.cast_sum,p.basis]
      simp [ite_mul,ordinary,mul_sum,← mul_assoc]

variable {U V W : Type} [Fintype V]

def lhs (x : Mat (p.I × U) (p.J × V)) (r : p.R) : Mat U V :=
  fun i j => ∑ a, ∑ b, p.left r a b * x (a,i) (b,j)

def rhs (y : Mat (p.J × V) (p.K × W)) (r : p.R) : Mat V W :=
  fun j k => ∑ a, ∑ b, p.right r a b * y (a,j) (b,k)

def evaluate (child : Mat U V → Mat V W → Mat U W)
    (x : Mat (p.I × U) (p.J × V)) (y : Mat (p.J × V) (p.K × W)) :
    Mat (p.I × U) (p.K × W) :=
  fun i k =>
    (∑ r, child (p.lhs x r) (p.rhs y r) i.2 k.2 * p.out r i.1 k.1) / p.scale

theorem evaluate_ok (child : Mat U V → Mat V W → Mat U W) (hc : child = ordinary)
    (x : Mat (p.I × U) (p.J × V)) (y : Mat (p.J × V) (p.K × W)) :
    p.evaluate child x y = ordinary x y := by
  subst child
  funext i k
  have hn : (p.scale : ℚ) ≠ 0 := by exact_mod_cast p.positive.ne'
  rw [evaluate,div_eq_iff hn]
  simp only [ordinary,Fintype.sum_prod_type,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul,mul_comm _ (p.scale : ℚ)]
  exact p.scalar (fun a b => x (a,i.2) (b,j)) (fun b c => y (b,j) (c,k.2)) i.1 k.1

#print axioms scalar
#print axioms evaluate_ok
end Certificate

end
end Rectangles.Grid.Fast
