import Jet
import Scalar
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace Rectangles.Grid
open Finset Polynomial
noncomputable section

def wt (m i : ℕ) : ℚ := (-1)^m * (m+1).choose (i+1)

lemma slope_coeff (n j : ℕ) : ((1-X:ℚ[X])^n).coeff j = (-1)^j * n.choose j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp [Polynomial.coeff_one,Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    rw [pow_succ',sub_mul,one_mul,coeff_sub,ih]
    cases j with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul,ih,Nat.choose_succ_succ,pow_succ]
      push_cast
      ring

lemma reduce_power (w k d : ℕ) :
    Jet w ((1-X)^d*reciprocal w (k+d)) (reciprocal w k) := by
  induction d with
  | zero => simp [Jet.refl]
  | succ d ih =>
    rw [pow_succ,mul_assoc,← Nat.add_assoc]
    exact (Jet.left _ (reciprocal_step w (k+d))).trans ih

lemma vanishing_sum (m q : ℕ) :
    ((reciprocal m (q+1))*(1-X)^(m+1)).coeff m = (q.choose m:ℚ) := by
  rw [mul_comm]
  by_cases h : m ≤ q
  · have hh := reduce_power m (q-m) (m+1) m le_rfl
    rw [show q-m+(m+1)=q+1 by omega,reciprocal_coeff le_rfl,Nat.sub_add_cancel h,
      Nat.choose_symm h] at hh
    exact hh
  · have hh := Jet.left ((1-X)^(m-q-1)) (reciprocal_ok m (q+1))
    rw [← mul_assoc,← pow_add,show m-q-1+(q+1+1)=m+1 by omega,mul_one] at hh
    rw [hh m le_rfl,slope_coeff,Nat.choose_eq_zero_of_lt (by omega : m-q-1 < m),
      Nat.choose_eq_zero_of_lt (by omega : q < m)]
    simp

lemma signed (m i : ℕ) (h : i ≤ m) : (-1:ℚ)^m * (-1)^i = (-1)^(m-i) := by
  rw [← pow_add,show m+i=m-i+(i+i) by omega,pow_add,sign_sq,mul_one]

theorem triangle (m q : ℕ) :
    (∑ i ∈ range (m+1), wt m i * loss i q) = ((q:ℚ)+1) * q.choose m := by
  rw [← vanishing_sum,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  apply sum_congr rfl
  intro i hi
  have he : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [reciprocal_coeff he,slope_coeff,wt,loss]
  have hs : (q+1+i).choose (q+1) = (i+q+1).choose i := by
    rw [← Nat.choose_symm (Nat.le_add_right (q+1) i),Nat.add_sub_cancel_left,
      show q+1+i=i+q+1 by omega]
  have ht : (m+1).choose (m-i) = (m+1).choose (i+1) := by
    rw [← Nat.choose_symm (by omega : m-i ≤ m+1),show m+1-(m-i)=i+1 by omega]
  rw [hs,ht,← signed _ _ he]
  push_cast
  ring

#print axioms triangle
end
end Rectangles.Grid
