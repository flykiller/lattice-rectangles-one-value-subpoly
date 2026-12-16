import Reduction
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Integer form of the last asymptotic implication, separated from
   the cost accounting of the network algorithm. -/
namespace Rectangles.Subpower
open Finset Geometry

def bits (n : ℕ) := Nat.log 2 (2*n) + 1
def gain (n : ℕ) := (Nat.log 2 (bits n)).sqrt

theorem inputFits (n : ℕ) : n ≤ 2 ^ bits n := by
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*n)
  change 2*n < 2 ^ bits n at this
  omega

theorem lattice (n : ℕ) :
    (solutions n (bits n)).card % 2^(6*bits n+1) = (rectangles n).card :=
  recover n (inputFits n)

theorem width_upper {n : ℕ} (hn : 0 < n) :
    2 ^ bits n ≤ 4*n := by
  have h := Nat.pow_log_le_self 2 (by omega : 2*n ≠ 0)
  rw [bits,pow_succ]
  omega

theorem gain_lower {n d : ℕ} (hn : 2 ^ (2 ^ (d*d)) ≤ n) : d ≤ gain n := by
  apply Nat.le_sqrt.mpr
  have h := Nat.log_mono_right (b:=2) (le_trans hn (by omega : n ≤ 2*n))
  rw [Nat.log_pow (by decide : 1 < 2)] at h
  have h1 : 2 ^ (d*d) ≤ bits n := h.trans (Nat.le_succ _)
  have he := Nat.log_mono_right (b:=2) h1
  rwa [Nat.log_pow (by decide : 1 < 2)] at he

theorem pointwise {n d c t : ℕ} (hn : 0 < n) (hd : 0 < d) (hc : 0 < c)
    (hlarge : d*c ≤ gain n) (hcost : t ^ gain n ≤ 2 ^ (bits n*c)) :
    t^d ≤ 4*n := by
  by_cases ht : t = 0
  · simp [ht,zero_pow hd.ne']
  have h := (Nat.pow_le_pow_right (Nat.pos_of_ne_zero ht) hlarge).trans hcost
  rw [pow_mul,pow_mul] at h
  exact ((Nat.pow_le_pow_iff_left hc.ne').mp h).trans (width_upper hn)

theorem all_powers (t : ℕ → ℕ) (c N : ℕ) (hc : 0 < c)
    (hcost : ∀ n ≥ N, t n ^ gain n ≤ 2 ^ (bits n * c))
    (d : ℕ) (hd : 0 < d) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → t n ^ d ≤ K*n := by
  let cutoff := max N (2^(2^((d*c)*(d*c))))
  let small := ∑ m ∈ range cutoff, t m ^ d
  refine ⟨4+small, by omega, ?_⟩
  intro n hn
  by_cases h : cutoff ≤ n
  · obtain ⟨hn1, hn2⟩ := max_le_iff.mp h
    exact (pointwise hn hd hc (gain_lower hn2) (hcost n hn1)).trans
      (Nat.mul_le_mul_right n (by omega))
  · have hsmall : t n ^ d ≤ small :=
      single_le_sum (f:=fun m => t m ^ d) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega : n < cutoff))
    exact hsmall.trans (le_trans (by omega : small ≤ 4+small) (Nat.le_mul_of_pos_right _ hn))

theorem square_root (t : ℕ → ℕ) (c N : ℕ) (hc : 0 < c)
    (hcost : ∀ n ≥ N, t n ^ gain n ≤ 2 ^ (bits n * c)) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → t n ^ 2 ≤ K*n :=
  all_powers t c N hc hcost 2 (by decide)

#print axioms lattice
#print axioms all_powers
#print axioms square_root
end Rectangles.Subpower
