import FieldImports
import Mathlib.Data.Nat.Choose.Sum

namespace Rectangles.Grid
open Finset
noncomputable section

/- A part n is labelled by n-1. Thus the weight of the label i is i+1. -/
def energy (i : ℕ) := i+1
def gain (i n : ℕ) : ℚ := n.choose i
def loss (i n : ℕ) : ℚ := (-1)^i * (((n+1)*(i+n+1).choose i : ℕ):ℚ)

lemma pos_energy (i : ℕ) : 0 < energy i := Nat.succ_pos _

lemma loss_sym_nat (i j : ℕ) :
    (j+1)*(i+j+1).choose i = (i+1)*(j+i+1).choose j := by
  have h := Nat.choose_mul_succ_eq (i+j) i
  have k := Nat.choose_mul_succ_eq (j+i) j
  rw [show i+j+1-i=j+1 by omega] at h
  rw [show j+i+1-j=i+1 by omega] at k
  rw [Nat.mul_comm,Nat.mul_comm (i+1),← h,← k,← Nat.choose_symm (Nat.le_add_right i j),
    Nat.add_sub_cancel_left,add_comm i j]

lemma sign_sq (i : ℕ) : (-1:ℚ)^(i+i) = 1 := by
  rw [← two_mul,pow_mul]
  simp

theorem loss_sym (i j : ℕ) : loss i j = (-1)^(energy i+energy j)*loss j i := by
  rw [loss,loss,loss_sym_nat,← mul_assoc,← pow_add]
  have h : energy i+energy j+j = i+(j+1+(j+1)) := by unfold energy; omega
  rw [h,pow_add,sign_sq,mul_one]

lemma factorial_identity (i j n : ℕ) :
    ((n+1)*(i+n+1).choose i) * n.choose j =
    ((j+1)*(i+j+1).choose i) * (i+n+1).choose (i+j+1) := by
  have h := Nat.choose_mul (n:=i+n+1) (k:=i+j+1) (s:=i) (by omega)
  rw [show i+n+1-i=n+1 by omega,show i+j+1-i=j+1 by omega] at h
  calc
    _ = (i+n+1).choose i * ((n+1)*n.choose j) := by ring
    _ = (j+1)*((i+n+1).choose i * (n+1).choose (j+1)) := by
      rw [Nat.add_one_mul_choose_eq]; ring
    _ = _ := by rw [← h]; ring

theorem kernel_scalar (i j n : ℕ) :
    loss i n * gain j n = loss i j * ((i+n+1).choose (i+j+1):ℚ) := by
  unfold loss gain
  rw [mul_assoc,mul_assoc,← Nat.cast_mul,← Nat.cast_mul,factorial_identity]

#print axioms loss_sym
#print axioms kernel_scalar
end
end Rectangles.Grid
