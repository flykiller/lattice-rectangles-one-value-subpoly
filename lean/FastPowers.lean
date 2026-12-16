import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Integer sums on [0,n). The formulas with divisions are executable.
   The multiplication identities below also certify exact divisibility. -/
namespace Rectangles.Fast
open Finset

def s1 (n : ℕ) : ℤ := n*((n:ℤ)-1)/2
def s2 (n : ℕ) : ℤ := (n:ℤ)*(n-1:ℤ)*(2*(n:ℤ)-1)/6
def s3 (n : ℕ) : ℤ := s1 n ^ 2

theorem times1 (n : ℕ) : 2 * ∑ i ∈ range n, (i:ℤ) = n*((n:ℤ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring

theorem times2 (n : ℕ) :
    6 * ∑ i ∈ range n, (i:ℤ)^2 = (n:ℤ)*(n-1:ℤ)*(2*(n:ℤ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring

theorem sum1 (n : ℕ) : ∑ i ∈ range n, (i:ℤ) = s1 n :=
  (Int.ediv_eq_of_eq_mul_right (by decide : (2:ℤ) ≠ 0) (times1 n).symm).symm

theorem sum2 (n : ℕ) : ∑ i ∈ range n, (i:ℤ)^2 = s2 n :=
  (Int.ediv_eq_of_eq_mul_right (by decide : (6:ℤ) ≠ 0) (times2 n).symm).symm

theorem s1_eq (n : ℕ) : 2*s1 n = (n:ℤ)*(n-1:ℤ) := by rw [← sum1,times1]
theorem s2_eq (n : ℕ) : 6*s2 n = (n:ℤ)*(n-1:ℤ)*(2*(n:ℤ)-1) := by rw [← sum2,times2]

theorem s1_add (n : ℕ) : s1 (n+1) = s1 n + n := by rw [← sum1,← sum1,sum_range_succ]
theorem s2_add (n : ℕ) : s2 (n+1) = s2 n + (n:ℤ)^2 := by rw [← sum2,← sum2,sum_range_succ]

theorem sum3 (n : ℕ) : ∑ i ∈ range n, (i:ℤ)^3 = s3 n := by
  induction n with
  | zero => simp [s3,s1]
  | succ n ih =>
    rw [sum_range_succ,ih,s3,s3,s1_add]
    linarith only [congrArg (fun x : ℤ => x*n) (s1_eq n)]

theorem s3_add (n : ℕ) : s3 (n+1) = s3 n + (n:ℤ)^3 := by rw [← sum3,← sum3,sum_range_succ]

theorem one_sum (n : ℕ) : ∑ _ ∈ range n, (1:ℤ) = n := by simp

theorem odd_sum (n : ℕ) : ∑ i ∈ range n, (2*(i:ℤ)+1) = (n:ℤ)^2 := by
  rw [sum_add_distrib,← mul_sum,times1,one_sum]
  ring

theorem delta_sum (n : ℕ) :
    ∑ i ∈ range n, (3*(i:ℤ)^2+3*(i:ℤ)+1) = (n:ℤ)^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

#print axioms sum3
#print axioms delta_sum
end Rectangles.Fast
