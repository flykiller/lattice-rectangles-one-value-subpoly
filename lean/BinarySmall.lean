import BinaryGrowth

namespace Rectangles.Grid.Binary
open Filter Rectangles.Subpower
open scoped Topology
noncomputable section

variable {s : Attempt}

theorem rows_dom (ha : Complete s) (k : ℕ) :
    ∀ᶠ n in atTop, clock n ^ k ≤ rows s n := by
  filter_upwards [bits_top.eventually (log_small (k*4) 1),
    clock_top.eventually (log_small 1 24),
    (axes_top ha).eventually (eventually_gt_atTop 0)] with n hb hc hm
  rw [one_mul] at hb
  rw [pow_one] at hc
  have hi := depth_gap hm
  have hu : clock n ≤ axes s n * depth s n * 4 := by
    rw [mul_assoc 3] at hi
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : (4:ℕ) ≠ 0)).mp
  rw [← pow_mul,rows,side,← pow_mul,← pow_mul]
  have hx : bits n < 2 ^ clock n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  exact hb.trans (hx.le.trans (Nat.pow_le_pow_right (by decide) (by rwa [← mul_assoc])))

lemma scale_floor (n : ℕ) : (bits n:ℝ) ≤ scaleU n * clock n := by
  have ht : (1:ℝ) ≤ clock n := by exact_mod_cast clock_pos n
  have hi : Real.sqrt (clock n) ≤ clock n := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  have he := clock_pos n
  rw [scaleU,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  gcongr

lemma rows_floor (ha : Complete s) :
    ∀ᶠ n in atTop, (rows s n:ℝ)^3 * clock n ≤ scaleU n := by
  filter_upwards [large_branch ha] with n hh
  have ht := clock_pos n
  refine le_of_mul_le_mul_right (le_trans ?_ (scale_floor n)) (by positivity)
  rw [mul_assoc,← pow_two]
  exact_mod_cast hh.2.2.2.1

theorem poly_small (ha : Complete s) (k : ℕ) :
    Tendsto (fun n => (rows s n:ℝ)^2 * (clock n:ℝ)^k / scaleU n) atTop (𝓝 0) := by
  have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp clock_top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => div_nonneg (by positivity) (scale_pos n).le)
  filter_upwards [rows_floor ha,rows_dom ha k] with n hh hi
  change _ ≤ 1 / (clock n:ℝ)
  rw [div_le_div_iff₀ (scale_pos n) (by exact_mod_cast clock_pos n),one_mul]
  have hu : (clock n:ℝ)^k ≤ rows s n := by exact_mod_cast hi
  apply le_trans _ hh
  rw [pow_succ _ 2]
  gcongr

lemma plain_small (k : ℕ) :
    Tendsto (fun n => (clock n:ℝ)^k / scaleU n) atTop (𝓝 0) := by
  have ht := (log_ratio (k+1)).comp bits_top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => div_nonneg (by positivity) (scale_pos n).le)
  refine Eventually.of_forall fun n => ?_
  have hb := bits_pos n
  change _ ≤ (clock n:ℝ)^(k+1) / bits n
  rw [pow_succ,div_le_div_iff₀ (scale_pos n) (by positivity),mul_assoc,mul_comm (clock n:ℝ)]
  exact mul_le_mul_of_nonneg_left (scale_floor n) (by positivity)

lemma scale_top : Tendsto scaleU atTop atTop := by
  have ht := (log_ratio 1).comp bits_top
  simp only [Function.comp_def,pow_one] at ht
  apply tendsto_atTop.2
  intro k
  filter_upwards [ht.eventually (gt_mem_nhds
    (by positivity : 0 < 1 / (|k|+1)))] with n hh
  have ht' := clock_pos n
  have hb' := bits_pos n
  have h : (clock n:ℝ) / bits n < 1/(|k|+1) := hh
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at h
  have hk : k ≤ |k| + 1 := by linarith [le_abs_self k]
  exact le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (clock n:ℝ))).trans
      (h.le.trans (scale_floor n))) (by positivity)

lemma side_top (ha : Complete s) : Tendsto (side s) atTop atTop := by
  apply tendsto_atTop_mono _ (axes_top ha)
  intro n
  exact (Nat.lt_two_pow_self (n:=axes s n)).le

#print axioms rows_dom
#print axioms poly_small
#print axioms plain_small
#print axioms scale_top
end
end Rectangles.Grid.Binary
