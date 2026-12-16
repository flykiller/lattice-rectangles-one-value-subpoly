import BinaryTariff
import BinaryDecoders

namespace Rectangles.Grid.Binary.Tasks
open Finset
open scoped Classical
noncomputable section

/-- Count a complete scan even if the first code works. Include the
    square search and one transfer search for each profile. -/
def probes (t : ℕ) :=
  (t+1) * ∑ m ∈ range (t+1),
    if 2^m ≤ t then 1 + Fintype.card (Profile (2^m)) else 0

lemma profiles {N t : ℕ} (h : N ≤ t) : Fintype.card (Profile N) ≤ 2^(t^4) := by
  apply (Fintype.card_subtype_le _).trans
  rw [Fintype.card_fun,Fintype.card_fin]
  have hc : Fintype.card (Pair N) ≤ t^2 := by
    have := count_pairs N
    have := Nat.pow_le_pow_left h 2
    omega
  have hb : N^2+1 ≤ 2^(t^2) := (Nat.succ_le_succ (Nat.pow_le_pow_left h 2)).trans
    (by exact Nat.lt_two_pow_self)
  apply (Nat.pow_le_pow_left hb _).trans
  apply (Nat.pow_le_pow_right (by positivity) hc).trans
  rw [← pow_mul,show t^2*t^2=t^4 by ring]

lemma probe_bound (t : ℕ) : probes t ≤ 2^(t+t+(t^4+1)) := by
  have h (m : ℕ) :
      (if 2^m ≤ t then 1 + Fintype.card (Profile (2^m)) else 0) ≤ 2^(t^4+1) := by
    split
    next h =>
      conv_rhs => rw [pow_succ,mul_two]
      exact Nat.add_le_add (by exact Nat.one_le_pow _ _ (by decide)) (profiles h)
    · exact Nat.zero_le _
  have ht : t+1 ≤ 2^t := Nat.lt_two_pow_self
  apply (Nat.mul_le_mul ht (sum_le_sum (s:=range (t+1)) (fun m _ => h m))).trans
  rw [sum_const,card_range,smul_eq_mul,← mul_assoc,pow_add 2 (t+t),pow_add 2 t]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)

/-- Upper counts per code before polynomial bit costs. There are six
    matrix coordinates at step at most t. For conversion there are
    two old half-edges per demand bit and one new bit per supply bit. -/
def tests (t : ℕ) := 2^(6*t + 3*t^5)

def catalogue (k n : ℕ) := unit k n 0 * (probes (clock n) * tests (clock n))

lemma catalogue_cost (k n : ℕ) : catalogue k n ≤ stamp (k+32) (clock n) 0 := by
  have h4 : clock n ^ 4 ≤ clock n ^ 5 := Nat.pow_le_pow_right (clock_pos n) (by decide)
  have := power_bound n
  have := clock_pos n
  apply feasible k le_rfl (i:=clock n+clock n+(clock n^4+1)+(6*clock n+3*clock n^5))
  · omega
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (probe_bound _)

lemma permutation_bound {m t : ℕ} (h : 2^m ≤ t) : m.factorial ≤ 2^(t^2) := by
  have hm : m ≤ t := (Nat.lt_two_pow_self (n:=m)).le.trans h
  apply (Nat.factorial_le_pow _).trans
  apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=m)).le m).trans
  rw [← pow_mul,← sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hm 2)

#print axioms profiles
#print axioms catalogue_cost
#print axioms permutation_bound
end
end Rectangles.Grid.Binary.Tasks
