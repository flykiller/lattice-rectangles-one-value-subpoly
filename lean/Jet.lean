import FieldImports
import Pluck

/- Only finitely many Taylor coefficients are needed. Work directly
   in Q[X], without an analytic convergence hypothesis. -/
namespace Rectangles.Grid
open Finset Polynomial
noncomputable section

def Jet (w : ℕ) (p q : ℚ[X]) := ∀ n ≤ w, p.coeff n = q.coeff n

namespace Jet

variable {w : ℕ} {p q r s : ℚ[X]}

@[refl] theorem refl (w : ℕ) (p : ℚ[X]) : Jet w p p := fun _ _ => rfl
@[symm] theorem symm (h : Jet w p q) : Jet w q p := fun n hn => (h n hn).symm
theorem trans (h : Jet w p q) (g : Jet w q r) : Jet w p r :=
  fun n hn => (h n hn).trans (g n hn)

theorem add (h : Jet w p q) (g : Jet w r s) : Jet w (p+r) (q+s) := by
  intro n hn
  rw [coeff_add,coeff_add,h n hn,g n hn]

theorem mul (h : Jet w p q) (g : Jet w r s) : Jet w (p*r) (q*s) := by
  intro n hn
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  rw [h ij.1 (by omega),g ij.2 (by omega)]

theorem left (u : ℚ[X]) (h : Jet w p q) : Jet w (u*p) (u*q) :=
  (refl w u).mul h

theorem right (h : Jet w p q) (u : ℚ[X]) : Jet w (p*u) (q*u) :=
  h.mul (refl w u)

theorem sum {I : Type} (s : Finset I) {f g : I → ℚ[X]} (h : ∀ i ∈ s, Jet w (f i) (g i)) :
    Jet w (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro n hn
  rw [finsetSum_coeff,finsetSum_coeff]
  exact sum_congr rfl (fun i hi => h i hi n hn)

theorem pick {I : Type} (x : List I) {f g : I → List I → ℚ[X]}
    (h : ∀ i v, Jet w (f i v) (g i v)) : Jet w (pluck x f) (pluck x g) := by
  induction x generalizing f g with
  | nil => exact refl _ _
  | cons i x ih =>
    rw [pluck,pluck]
    exact (h i x).add (ih (fun j v => h j (i::v)))

end Jet

def reciprocal (w k : ℕ) : ℚ[X] := ∑ j ∈ range (w+1), C (((k+j).choose k : ℕ):ℚ)*X^j

theorem reciprocal_coeff {w n : ℕ} (hn : n ≤ w) (k : ℕ) :
    (reciprocal w k).coeff n = ((k+n).choose k:ℚ) := by
  rw [reciprocal,finsetSum_coeff,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow,ite_eq_right (Ne.symm hj)]

theorem reciprocal_step (w k : ℕ) :
    Jet w ((1-X)*reciprocal w (k+1)) (reciprocal w k) := by
  intro n hn
  rw [sub_mul,one_mul,coeff_sub,reciprocal_coeff hn,reciprocal_coeff hn]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_X_mul,reciprocal_coeff (show n ≤ w by omega),
      show k+1+(n+1)=k+(n+1)+1 by omega,Nat.choose_succ_succ,
      show k+(n+1)=k+1+n by omega]
    push_cast
    ring

theorem reciprocal_ok (w k : ℕ) :
    Jet w ((1-X)^(k+1)*reciprocal w k) 1 := by
  induction k with
  | zero =>
    rw [pow_one]
    intro n hn
    rw [sub_mul,one_mul,coeff_sub,reciprocal_coeff hn]
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_X_mul,reciprocal_coeff (show n ≤ w by omega)]
      simp [Polynomial.coeff_one]
  | succ k ih =>
    rw [pow_succ,mul_assoc]
    exact (Jet.left _ (reciprocal_step w k)).trans ih

#print axioms reciprocal_ok
end
end Rectangles.Grid
