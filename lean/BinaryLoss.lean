import BinaryPartition

namespace Rectangles.Grid.Binary
open Real
noncomputable section

variable {A C D t : ℝ}

def lossCoeff (D : ℝ) := 1+2*D

/-- Split the logarithmic error between relative and absolute terms. -/
lemma loss_absorb {z e : ℝ} (ht : 1 ≤ t) (hd : 1 ≤ D)
    (he : e^4 ≤ D*(z+1)) :
    (1+t)*e^2 ≤ z/(2*t) + lossCoeff D * t^3 := by
  have hp : 0 < t := by linarith
  have hD : 0 < D := by linarith
  have hi : 4*t^2*e^2 ≤ z+1+4*D*t^4 := by
    apply le_of_mul_le_mul_left _ hD
    linarith only [sq_nonneg (e^2-2*D*t^2),he]
  have hu : 1 ≤ t^4 := one_le_pow₀ ht
  have hv := mul_le_mul_of_nonneg_right (show 1+t ≤ 2*t by linarith) (sq_nonneg e)
  apply hv.trans
  rw [lossCoeff]
  field_simp
  linarith only [hi,hu]

lemma loss_reverse {y w a : ℝ} (ht : 1 ≤ t) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (he : y ≤ (1+1/t)*a^2 + (y/(2*t)+w)) :
    y ≤ (1+3/t)*a^2 + 2*w := by
  have hp : 0 < t := by linarith
  have ht' : 0 ≤ t-1 := by linarith
  field_simp at he ⊢
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ t+1 by positivity),
    mul_nonneg ht' hy, mul_nonneg ht' (sq_nonneg a),mul_nonneg ht' (mul_nonneg hp.le hw)]

lemma rank_sq (hr : PartitionLaw A C) (ht : 1 ≤ t) (hd : 1 ≤ D)
    (hl : ∀ j : ℕ, loss C j ^ 4 ≤ D*(A*j+1)) (d j : ℕ) :
    (rankLog d j:ℝ)^2 ≤ (1+2/t)*(A*j) + lossCoeff D*t^3 := by
  have hp : 0 < t := by linarith
  have ha := hr.factor
  have hj : 0 ≤ A*j := by positivity
  have he := young hp (by positivity) (above_rank hr d j)
  rw [sq_sqrt hj] at he
  have h := loss_absorb ht hd (hl j)
  refine (he.trans (add_le_add le_rfl h)).trans ?_
  field_simp
  linarith only [hj]

lemma level_sq (hr : PartitionLaw A C) (ht : 1 ≤ t) (hd : 1 ≤ D)
    (hl : ∀ j : ℕ, loss C j ^ 4 ≤ D*(A*j+1)) (a : ℕ) :
    A*level a ≤ (1+3/t)*(a:ℝ)^2 + (2*lossCoeff D+A)*t^3 := by
  have hp : 0 < t := by linarith
  have ha := hr.factor
  have hw : 0 ≤ lossCoeff D := by unfold lossCoeff; positivity
  cases h : level a with
  | zero => rw [Nat.cast_zero,mul_zero]; positivity
  | succ j =>
    have hj : 0 ≤ A*j := by positivity
    have he := young hp (sqrt_nonneg _) (below_level hr (by rw [h]; omega : j < level a))
    rw [sq_sqrt hj] at he
    have hh := loss_absorb ht hd (hl j)
    have hu := loss_reverse ht hj (by positivity : 0 ≤ lossCoeff D * t^3)
      (he.trans (add_le_add le_rfl hh))
    rw [Nat.cast_succ]
    linarith only [hu,le_mul_of_one_le_right (show 0 ≤ A by linarith) (one_le_pow₀ ht (n:=3))]

#print axioms loss_absorb
#print axioms loss_reverse
#print axioms rank_sq
#print axioms level_sq
end
end Rectangles.Grid.Binary
