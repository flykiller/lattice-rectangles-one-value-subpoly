import FastPowers

namespace Rectangles.Fast
open Finset

def pos (n : ℕ) := Icc 1 n

@[simp] theorem mem_pos {i n : ℕ} : i ∈ pos n ↔ 0 < i ∧ i ≤ n := mem_Icc

@[simp] theorem pos_zero : pos 0 = ∅ := by ext; simp; omega

theorem pos_add (n : ℕ) : pos (n+1) = insert (n+1) (pos n) := by
  ext i
  simp only [mem_insert,mem_pos]
  omega

theorem sum_pos_add (n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ pos (n+1), f i = (∑ i ∈ pos n, f i) + f (n+1) := by
  rw [pos_add,sum_insert (by simp),add_comm]

theorem sum_pos_range (n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ pos n, f i = ∑ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_pos_add,sum_range_succ,ih]

theorem sum_pos_clip {n m : ℕ} (hm : m ≤ n) (f : ℕ → ℤ) :
    ∑ i ∈ pos m, f i = ∑ i ∈ pos n, if i ≤ m then f i else 0 := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_pos,mem_filter]
  omega

theorem sum_pos_enlarge {n m : ℕ} (hm : m ≤ n) (f : ℕ → ℤ)
    (he : ∀ i ∈ pos n, m < i → f i = 0) :
    ∑ i ∈ pos m, f i = ∑ i ∈ pos n, f i := by
  rw [sum_pos_clip hm]
  apply sum_congr rfl
  intro i hi
  split
  · rfl
  · next h => exact (he i hi (by omega)).symm

def p1 (n : ℕ) := s1 (n+1)
def p2 (n : ℕ) := s2 (n+1)
def p3 (n : ℕ) := s3 (n+1)

theorem p1_add (n : ℕ) : p1 (n+1) = p1 n + ((n:ℤ)+1) := by
  unfold p1
  rw [s1_add (n+1),Nat.cast_succ]

theorem p2_add (n : ℕ) : p2 (n+1) = p2 n + ((n:ℤ)+1)^2 := by
  unfold p2
  rw [s2_add (n+1),Nat.cast_succ]

theorem p3_add (n : ℕ) : p3 (n+1) = p3 n + ((n:ℤ)+1)^3 := by
  unfold p3
  rw [s3_add (n+1),Nat.cast_succ]

theorem p1_eq (n : ℕ) : 2*p1 n = (n:ℤ)^2+n := by
  have h := s1_eq (n+1)
  rw [Nat.cast_succ] at h
  unfold p1
  linarith

theorem p2_eq (n : ℕ) : 6*p2 n = 2*(n:ℤ)^3+3*(n:ℤ)^2+n := by
  have h := s2_eq (n+1)
  rw [Nat.cast_succ] at h
  unfold p2
  linarith

theorem pos_sum_one (n : ℕ) : ∑ _ ∈ pos n, (1:ℤ) = n := by
  rw [sum_pos_range,one_sum]

theorem pos_sum1 (n : ℕ) : ∑ i ∈ pos n, (i:ℤ) = p1 n := by
  rw [sum_pos_range,p1,← sum1,sum_range_succ']; simp

theorem pos_sum2 (n : ℕ) : ∑ i ∈ pos n, (i:ℤ)^2 = p2 n := by
  rw [sum_pos_range,p2,← sum2,sum_range_succ']; simp

theorem pos_sum3 (n : ℕ) : ∑ i ∈ pos n, (i:ℤ)^3 = p3 n := by
  rw [sum_pos_range,p3,← sum3,sum_range_succ']; simp

#print axioms sum_pos_clip
end Rectangles.Fast
