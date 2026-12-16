import BinaryRun

namespace Rectangles.Grid.Binary
open Filter Finset Real
open scoped Topology
noncomputable section

def copyCoeff (s : Attempt) (n : ℕ) :=
  20/((side s n:ℝ)^2)+(clock n:ℝ)/scaleU n

def copyBits (s : Attempt) (n : ℕ) := ⌈copyCoeff s n*scaleU n⌉₊

variable {s : Attempt} {H : ℝ}

lemma side_square (s : Attempt) (n : ℕ) : axes s n ≤ (side s n)^2 := by
  have hp := side_pos s n
  apply le_trans (show axes s n ≤ side s n from (Nat.lt_two_pow_self (n:=axes s n)).le)
  nlinarith

theorem copy_limit (ha : Complete s) :
    Tendsto (fun n => (copyBits s n:ℝ)/scaleU n) atTop (𝓝 0) := by
  apply ceil_ratio (f:=copyCoeff s)
  · have hs : Tendsto (fun n => (side s n)^2) atTop atTop :=
      tendsto_atTop_mono (side_square s) (axes_top ha)
    have ht : Tendsto (fun n => 20/(((side s n)^2:ℕ):ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs)
    simpa only [Nat.cast_pow,pow_one,add_zero] using! ht.add (plain_small 1)
  · intro n
    have := scale_pos n
    unfold copyCoeff
    positivity

lemma coarse_terminal (ha : Complete s) (hH : 0 ≤ H) (h : CrossBound H) :
    ∀ᶠ n in atTop, ∀ (g : BitGraph (side s n)), Terminal s n g →
      (side s n:ℝ)^2 * g.energy ≤ 400*massUnit s n := by
  filter_upwards [terminal_budget ha hH h,
    (grid_limit ha H).eventually (gt_mem_nhds (by norm_num : (192:ℝ) < 200))]
    with n he ht g hg
  have hm : 0 ≤ massUnit s n := by unfold massUnit; positivity
  linarith only [he g hg,mul_le_mul_of_nonneg_right ht.le hm]

lemma length_twenty {n : ℕ} (g : BitGraph (side s n)) (B : Maximum g)
    (he : (side s n:ℝ)^2 * g.energy ≤ 400*massUnit s n) :
    (B.val:ℝ) ≤ 20 * scaleU n := by
  have hu := scale_pos n
  have hm : (axes s n:ℝ) ≤ (side s n:ℝ)^2 := by exact_mod_cast side_square s n
  have hi : 0 < (side s n:ℝ) := by exact_mod_cast side_pos s n
  have hh : (B.val:ℝ)^2 ≤ (20 * scaleU n)^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hi 2)
    apply le_trans (mul_le_mul_of_nonneg_left B.square (sq_nonneg _))
    apply he.trans
    unfold massUnit
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (scaleU n))]
  exact le_of_sq_le_sq hh (by positivity)

lemma copies_fit {n : ℕ} {g : BitGraph (side s n)} (B : Maximum g) (f : Item B.profile)
    (he : (side s n:ℝ)^2 * g.energy ≤ 400*massUnit s n)
    (ht : f.step ≤ clock n) :
    B.times f.step * f.step ≤ copyBits s n := by
  have hp := side_pos s n
  have hs : (0:ℝ) < side s n := by positivity
  have ht' : (f.step:ℝ) ≤ clock n := by exact_mod_cast ht
  have hc := (copies_bound B.pos f.positive (pow_pos hp 2)).2
  have hh : (B.times f.step:ℝ)*f.step*(side s n:ℝ)^2 ≤ B.val+f.step*(side s n:ℝ)^2 := by
    unfold Maximum.times
    exact_mod_cast hc
  suffices (B.times f.step:ℝ)*f.step ≤ (copyBits s n:ℝ) by exact_mod_cast this
  have hu := scale_pos n
  refine le_trans ?_ (Nat.le_ceil _)
  rw [copyCoeff,add_mul,div_mul_cancel₀ _ hu.ne']
  field_simp
  linarith only [hh,length_twenty g B he,mul_le_mul_of_nonneg_right ht' (sq_nonneg (side s n:ℝ))]

#print axioms copy_limit
#print axioms copies_fit
end
end Rectangles.Grid.Binary
