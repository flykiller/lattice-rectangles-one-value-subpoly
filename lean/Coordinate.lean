import Triangle
import Reversal

/- The coefficient of X^j in X^n(1-X)^d. Reversal exchanges the
   direction in which the intermediate bag is read. -/
namespace Rectangles.Grid
open Finset Polynomial
noncomputable section

def coord (d j n : ℕ) : ℚ :=
  if n ≤ j then (-1:ℚ)^(j-n) * d.choose (j-n) else 0

theorem coord_vanish {d j n : ℕ} (h : j < n ∨ d+n < j) : coord d j n = 0 := by
  rw [coord]
  split
  next => rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]
  next => rfl

theorem coord_turn {d j n k : ℕ} (h : j ≤ d+k) :
    (-1:ℚ)^d * coord d (d+k-j) n = coord d (j+n) k := by
  by_cases ha : j+n < k
  · rw [coord_vanish (show d+k-j < n ∨ d+n < d+k-j by omega),
      coord_vanish (Or.inl ha),mul_zero]
  by_cases hb : d+k < j+n
  · rw [coord_vanish (Or.inl (show d+k-j < n by omega)),
      coord_vanish (Or.inr hb),mul_zero]
  rw [coord,coord,ite_eq_left (by omega),ite_eq_left (by omega),← mul_assoc,
    signed _ _ (by omega),← Nat.choose_symm (show d+k-j-n ≤ d by omega),
    show d-(d+k-j-n)=j+n-k by omega]

lemma length_le_height (x : List ℕ) : x.length ≤ height energy x := by
  induction x with
  | nil => exact le_rfl
  | cons i x ih => rw [List.length_cons,height_cons,energy]; omega

variable {N : ℕ}

lemma le_mass (b : Bag (Fin N)) (i : Fin N) : b i ≤ mass size b :=
  calc
    b i ≤ size i * b i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    _ ≤ mass size b := single_le_sum (f := fun j => size j * b j) (fun _ _ => Nat.zero_le _)
      (mem_univ i)

abbrev flow (x : List ℕ) (t s : Bag (Fin N)) : ℚ := matrix birth death x t s

theorem coeff_zero (x y : List ℕ) (t s : Bag (Fin N))
    (h : mass size s + height energy y ≤ N) {r : ℕ} (hr : r ≤ N) :
    (four N x y t s).coeff r =
    ∑ b ∈ cube (Fin N) N, flow x t b * flow y b s / fac b *
      coord (height energy x+height energy y) r (mass size b) := by
  have hh (i : Fin N) : s i + y.length ≤ N :=
    (Nat.add_le_add (le_mass s i) (length_le_height y)).trans h
  rw [← four_jet N x y t s hh r hr,sew,link,mul_sum,finsetSum_coeff]
  apply sum_congr rfl
  intro b _
  rw [mul_left_comm _ (C _),coeff_C_mul,coeff_mul_X_pow',slope_coeff,coord]

#print axioms coord_turn
#print axioms coeff_zero
end
end Rectangles.Grid
