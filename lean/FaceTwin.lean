import Reflection
import PolyMix

namespace Rectangles.Grid
open Finset Polynomial
noncomputable section

variable {N : ℕ}

def Symmetry (n : ℕ) (f g : PolyTable N) :=
  ∀ t s, Twin (n + mass size t + mass size s) (f t s) (g t s)

lemma start_twin (N : ℕ) : Symmetry 0 (start N) (start N) := by
  intro t s
  rw [zero_add,start,ground]
  unfold vacuum
  by_cases h : t=s
  · subst s
    rw [ite_eq_left rfl]
    have hh := (Twin.left (mass size t)).mul (Twin.right (mass size t))
    rw [mul_one,one_mul] at hh
    exact Twin.times _ hh
  · rw [ite_eq_right h,map_zero,zero_mul]
    exact Twin.zero _

theorem act_twin {n : ℕ} {f g : PolyTable N} (h : Symmetry n f g)
    (c b c' b' : Fin N → ℚ[X])
    (hc : ∀ i, Twin (size i) (c i) (c' i)) (hb : ∀ i, Twin (size i) (b i) (b' i)) :
    Symmetry n (act c b f) (act c' b' g) := by
  intro t s
  rw [act,act]
  apply Twin.add
  · apply Twin.sum
    intro i _
    by_cases ht : 0 < t i
    · have he := (hc i).mul (Twin.cast (t i) (h (down t i) s))
      rw [show size i + (n + mass size (down t i) + mass size s) =
          n + mass size t + mass size s by rw [mass_down size t i ht]; omega] at he
      exact he
    · simp only [hit,show t i = 0 by omega,Nat.cast_zero,zero_mul,mul_zero]
      exact Twin.zero _
  · apply Twin.sum
    intro i _
    by_cases hs : 0 < s i
    · have he := (hb i).mul (Twin.cast (s i) (h t (down s i)))
      rw [show size i + (n + mass size t + mass size (down s i)) =
          n + mass size t + mass size s by rw [mass_down size s i hs]; omega] at he
      exact he
    · simp only [hit,show s i = 0 by omega,Nat.cast_zero,zero_mul,mul_zero]
      exact Twin.zero _

def turnFront (N : ℕ) (i : ℕ) : PolyTable N →ₗ[ℚ[X]] PolyTable N :=
  (X-1:ℚ[X])^(energy i) • rightOp size X C birth death i
def turnBack (N : ℕ) (i : ℕ) : PolyTable N →ₗ[ℚ[X]] PolyTable N :=
  (X-1:ℚ[X])^(energy i) • leftOp size X C birth death i
def turnKernel (i j : ℕ) : ℚ[X] := C (loss i j)*X^(energy i)

lemma op_twin {n : ℕ} {f g : PolyTable N} (h : Symmetry n f g) (i : ℕ) :
    Symmetry n (leftOp size X C birth death i f) (rightOp size X C birth death i g) := by
  apply act_twin h
  · intro j
    simpa only [mul_one] using Twin.times (birth i j) (Twin.right (size j))
  · intro j
    simpa only [mul_one] using Twin.times (death i j) (Twin.left (size j))

lemma op_twin' {n : ℕ} {f g : PolyTable N} (h : Symmetry n f g) (i : ℕ) :
    Symmetry n (rightOp size X C birth death i f) (leftOp size X C birth death i g) := by
  apply act_twin h
  · intro j
    simpa only [mul_one] using Twin.times (birth i j) (Twin.left (size j))
  · intro j
    simpa only [mul_one] using Twin.times (death i j) (Twin.right (size j))

theorem front_twin {n : ℕ} {f g : PolyTable N} (h : Symmetry n f g) (i : ℕ) :
    Symmetry (energy i + n) (front N i f) (turnFront N i g) := by
  intro t s
  have hh := (Twin.slope (energy i)).mul (op_twin h i t s)
  rw [← add_assoc,← add_assoc] at hh
  exact hh

theorem back_twin {n : ℕ} {f g : PolyTable N} (h : Symmetry n f g) (i : ℕ) :
    Symmetry (energy i + n) (back N i f) (turnBack N i g) := by
  intro t s
  have hh := (Twin.slope (energy i)).mul (op_twin' h i t s)
  rw [← add_assoc,← add_assoc] at hh
  exact hh

theorem kernel_twin (i j : ℕ) : Twin (energy i+energy j) (kernel i j) (turnKernel i j) := by
  have hh := (Twin.right (energy i)).mul (Twin.left (energy j))
  rw [one_mul,mul_one] at hh
  exact Twin.times _ hh

#print axioms act_twin
end
end Rectangles.Grid
