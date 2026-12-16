import Jet
import Mathlib.Algebra.Polynomial.Reverse

namespace Rectangles.Grid
open Finset Polynomial
noncomputable section

/-- Two affine charts of a homogeneous polynomial of degree n. -/
structure Twin (n : ℕ) (f g : ℚ[X]) : Prop where
  degree : f.natDegree ≤ n
  reflect_eq : reflect n f = g

namespace Twin
variable {n m : ℕ} {a b c d : ℚ[X]}

theorem coeff (h : Twin n a b) {j : ℕ} (hj : j ≤ n) :
    b.coeff j = a.coeff (n-j) := by
  rw [← h.reflect_eq,coeff_reflect,revAt_le hj]

theorem zero (n : ℕ) : Twin n 0 0 := ⟨by simp,reflect_zero⟩

theorem add (h : Twin n a b) (g : Twin n c d) : Twin n (a+c) (b+d) :=
  ⟨natDegree_add_le _ _ |>.trans (max_le h.degree g.degree),
    by rw [reflect_add,h.reflect_eq,g.reflect_eq]⟩

theorem mul (h : Twin n a b) (g : Twin m c d) : Twin (n+m) (a*c) (b*d) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.degree g.degree),
    by rw [reflect_mul _ _ h.degree g.degree,h.reflect_eq,g.reflect_eq]⟩

theorem constant (z : ℚ) : Twin 0 (C z) (C z) := ⟨by simp,by simp [reflect_C]⟩

theorem times (z : ℚ) (h : Twin n a b) : Twin n (C z*a) (C z*b) := by
  simpa only [zero_add] using (constant z).mul h

theorem cast (k : ℕ) (h : Twin n a b) : Twin n ((k:ℚ[X])*a) ((k:ℚ[X])*b) := by
  simpa using times k h

theorem right (n : ℕ) : Twin n 1 (X^n) := ⟨by simp,reflect_one _⟩
theorem left (n : ℕ) : Twin n (X^n) 1 :=
  ⟨by simp,by rw [reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero]⟩

theorem slope (n : ℕ) : Twin n ((1-X)^n) ((X-1)^n) := by
  have hh : Twin 1 (1-X) (X-1) := by
    refine ⟨natDegree_sub_le _ _ |>.trans (by simp),?_⟩
    rw [reflect_sub,reflect_one,pow_one,(by simp : reflect 1 (X:ℚ[X]) = 1)]
  induction n with
  | zero => simpa only [pow_zero] using right 0
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hh

theorem sum {I : Type} (s : Finset I) {f g : I → ℚ[X]} (h : ∀ i ∈ s, Twin n (f i) (g i)) :
    Twin n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem pick {I : Type} (x : List I) {f g : I → List I → ℚ[X]}
    (h : ∀ i v, i ∈ x → x.Perm (i::v) → Twin n (f i v) (g i v)) :
    Twin n (pluck x f) (pluck x g) := by
  induction x generalizing f g with
  | nil => exact zero _
  | cons i x ih =>
    rw [pluck,pluck]
    refine (h i x (by simp) (List.Perm.refl _)).add (ih ?_)
    exact fun j l hj hp =>
      h j (i::l) (by simp [hj]) ((hp.cons i).trans (List.Perm.swap _ _ _))

end Twin
end
end Rectangles.Grid
