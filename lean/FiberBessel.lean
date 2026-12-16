import FiberMean

/- An elementary finite Bessel inequality with no divisions by small norms.
   The vector used for each summand is the centered indicator of an event. -/
namespace Rectangles.Grid.Fibers
open Finset Cube
noncomputable section

variable {X J : Type} [Fintype X]

def dot (f g : X → ℝ) := mean (fun x => f x * g x)

lemma dot_sum (s : Finset J) (a : J → ℝ) (f : X → ℝ) (g : J → X → ℝ) :
    dot f (fun x => ∑ j ∈ s, a j * g j x) = ∑ j ∈ s, a j * dot f (g j) := by
  simp only [dot,mul_sum,mul_left_comm (f _) (a _)]
  rw [mean_sum]
  exact sum_congr rfl fun j _ => mean_mul _ _

lemma projection {s : Finset J} {g : J → X → ℝ}
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dot (g i) (g j) = 0)
    (a : J → ℝ) {j : J} (hj : j ∈ s) :
    dot (g j) (fun x => ∑ i ∈ s, a i * g i x) = a j * dot (g j) (g j) := by
  rw [dot_sum,sum_eq_single_of_mem j hj]
  intro i hi h
  rw [ho _ hj _ hi (Ne.symm h),mul_zero]

theorem bessel {p : ℝ} (hp : 0 < p) (f : X → ℝ) (s : Finset J) (g : J → X → ℝ)
    (hb : ∀ j ∈ s, dot (g j) (g j) ≤ p)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dot (g i) (g j) = 0) :
    ∑ j ∈ s, dot f (g j) ^ 2 ≤ p * mean (fun x => f x ^ 2) := by
  let a := fun j => dot f (g j)
  let d := fun x => ∑ j ∈ s, a j * g j x
  have he : dot f d = ∑ j ∈ s, dot f (g j) ^ 2 := by
    unfold d
    rw [dot_sum]
    simp only [a,sq]
  have hm : dot d d ≤ p * dot f d := by
    rw [he,mul_sum]
    change dot d (fun x => ∑ j ∈ s, a j * g j x) ≤ _
    rw [dot_sum]
    refine sum_le_sum fun j hj => ?_
    have ht : dot d (g j) = dot (g j) d := by simp only [dot,mul_comm]
    rw [ht]
    unfold d
    rw [projection ho a hj]
    change a j * (a j * dot (g j) (g j)) ≤ p * a j ^ 2
    rw [← mul_assoc,← sq,mul_comm p]
    exact mul_le_mul_of_nonneg_left (hb j hj) (sq_nonneg _)
  have hn : 0 ≤ mean (fun x => p^2 * f x^2 - 2*p*(f x * d x) + d x * d x) := by
    apply mean_nonneg
    intro x
    nlinarith only [sq_nonneg (p*f x-d x)]
  rw [mean_add,mean_sub,mean_mul,mean_mul] at hn
  change 0 ≤ p^2 * mean (fun x => f x ^ 2) - 2*p*dot f d + dot d d at hn
  rw [← he,← mul_le_mul_iff_right₀ hp]
  linarith only [hn,hm]

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]

theorem disjoint_tests (f : (I → A) → ℝ) (s : Finset J)
    (scope : J → Finset I) (v : J → I → A) {r : ℕ}
    (hr : ∀ j ∈ s, (scope j).card = r)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (scope i) (scope j)) :
    (∑ j ∈ s, (given f (scope j) (v j) - mean f)^2) * mass A r ≤
      mean (fun x => f x ^ 2) := by
  let g := fun j => delta (scope j) (v j)
  have hb : ∀ j ∈ s, dot (g j) (g j) ≤ mass A r := by
    intro j hj
    rw [← hr j hj]
    exact length _ _
  have ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dot (g i) (g j) = 0 :=
    fun i hi j hj h => perpendicular _ _ _ _ (hd i hi j hj h)
  have hh := bessel (mass_pos A r) f s g hb ho
  rw [← mul_le_mul_iff_right₀ (mass_pos A r)]
  refine le_trans (le_of_eq ?_) hh
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [dot,show g j = delta (scope j) (v j) by rfl,centered,hr j hj]
  ring

#print axioms bessel
#print axioms disjoint_tests
end
end Rectangles.Grid.Fibers
