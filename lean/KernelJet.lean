import Jet
import Scalar
import Normal

namespace Rectangles.Grid
open Finset Polynomial
noncomputable section

def size {N : ℕ} (i : Fin N) := i.val+1
def birth {N : ℕ} (i : ℕ) (n : Fin N) : ℚ := gain i n.val
def death {N : ℕ} (i : ℕ) (n : Fin N) : ℚ := loss i n.val

def raw (N i j : ℕ) : ℚ[X] :=
  interaction (@size N) X C birth death i j

def kernel (i j : ℕ) : ℚ[X] := C (loss i j)*X^(energy j)

lemma raw_coeff (N i j n : ℕ) (hn : n ≤ N) :
    (raw N i j).coeff n =
    if n = 0 then 0 else loss i (n-1)*gain j (n-1) := by
  have he (m : Fin N) :
      C (death i m) * X^size m * C (birth j m) =
        C (loss i m.val * gain j m.val)*X^(m.val+1) := by
    rw [map_mul]
    unfold birth death size
    ring
  simp only [raw,interaction,he,finsetSum_coeff,coeff_C_mul_X_pow]
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_eq_single (⟨n,by omega⟩:Fin N)]
    · simp
    · intro b _ hb
      exact ite_eq_right (fun h => hb (Fin.ext (by dsimp; omega)))
    · simp

theorem raw_jet (N i j : ℕ) :
    Jet N (raw N i j) (kernel i j * reciprocal N (i+j+1)) := by
  intro n hn
  rw [raw_coeff _ _ _ _ hn,kernel,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  cases n with
  | zero => simp [energy]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one,kernel_scalar]
    by_cases h : j ≤ n
    · rw [ite_eq_left (show energy j ≤ n+1 by unfold energy; omega),
        reciprocal_coeff (by omega),show i+j+1+(n+1-energy j)=i+n+1 by unfold energy; omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega : i+n+1 < i+j+1),
        ite_eq_right (show ¬energy j ≤ n+1 by unfold energy; omega),Nat.cast_zero]

theorem kernel_jet (N i j : ℕ) :
    Jet N ((1-X)^(energy i)*(1-X)^(energy j)*raw N i j) (kernel i j) := by
  refine (Jet.left _ (raw_jet N i j)).trans ?_
  rw [← pow_add,show energy i+energy j=i+j+1+1 by unfold energy; omega,mul_left_comm]
  simpa only [mul_one] using Jet.left (kernel i j) (reciprocal_ok N (i+j+1))

#print axioms kernel_jet
end
end Rectangles.Grid
