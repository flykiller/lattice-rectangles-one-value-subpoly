import BinarySelector
import BinaryCopies

/- The search may be arbitrarily slow as a function of its dimension.
   None of the estimates below asks for an effective rate. -/
namespace Rectangles.Grid.Binary
open Filter Rectangles.Subpower
open scoped Topology Classical
noncomputable section

lemma digits_pos (b : ℕ) : 0 < digits b := Nat.succ_pos _
lemma clock_pos (n : ℕ) : 0 < clock n := digits_pos _
lemma bits_pos (n : ℕ) : 0 < bits n := Nat.succ_pos _

lemma digits_le {b : ℕ} (h : 0 < b) : digits b ≤ b :=
  Nat.log_lt_self 2 h.ne'

lemma digits_pow {b : ℕ} (h : 0 < b) : 2^digits b ≤ 2*b := by
  rw [digits,pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  exact Nat.pow_log_le_self _ h.ne'

theorem log_ratio (k : ℕ) :
    Tendsto (fun b => (digits b:ℝ)^k / b) atTop (𝓝 0) := by
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt k
    (by norm_num : (1:ℝ) < 2)).comp digits_top).const_mul 2
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => by positivity)
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hu : (2:ℝ)^digits b ≤ 2*b := by exact_mod_cast digits_pow hb
  change _ ≤ 2 * ((digits b:ℝ)^k / 2^digits b)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (digits b:ℝ)^k)

theorem log_small (k c : ℕ) : ∀ᶠ b in atTop, c * digits b ^ k ≤ b := by
  have ht := (log_ratio k).const_mul (c:ℝ)
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with b hb hi
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : (0:ℝ) < b),one_mul] at hi
  exact_mod_cast hi.le

def side (s : Attempt) (n : ℕ) := 2 ^ axes s n
def rows (s : Attempt) (n : ℕ) := side s n ^ depth s n
def scaleU (n : ℕ) := (bits n:ℝ) / Real.sqrt (clock n)

lemma side_pos (s : Attempt) (n : ℕ) : 0 < side s n := by unfold side; positivity
lemma rows_pos (s : Attempt) (n : ℕ) : 0 < rows s n :=
  pow_pos (side_pos s n) _
lemma scale_pos (n : ℕ) : 0 < scaleU n := by
  have ht := clock_pos n
  have hb := bits_pos n
  unfold scaleU
  positivity

lemma scale_sq (n : ℕ) : scaleU n ^ 2 = (bits n:ℝ)^2 / clock n := by
  rw [scaleU,div_pow,Real.sq_sqrt (by positivity)]

lemma axes_bound (s : Attempt) (n : ℕ) : axes s n ≤ digits (clock n) :=
  Nat.findGreatest_le _

lemma depth_le (s : Attempt) (n : ℕ) : depth s n ≤ clock n := by
  unfold depth levelsOf
  exact (Nat.div_le_self _ _).trans (by omega)

lemma depth_gap {s : Attempt} {n : ℕ} (hm : 0 < axes s n) :
    clock n ≤ 3 * axes s n * depth s n + 6 * digits (clock n) := by
  have h := (levels_bounds (t:=clock n) hm).1
  have hl := axes_bound s n
  unfold depth
  omega

variable {s : Attempt}

theorem depth_top (ha : Complete s) : Tendsto (depth s) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [(axes_top ha).eventually (eventually_gt_atTop 0),
    clock_top.eventually (log_small 1 (3*k+6))] with n hm h
  rw [pow_one,add_mul,mul_right_comm 3] at h
  have hh := depth_gap hm
  have hi := (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 3 (axes_bound s n)))
  exact Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < 3*axes s n)

theorem ratio_top (ha : Complete s) :
    Tendsto (fun n => 3 * (axes s n:ℝ) * depth s n / clock n) atTop (𝓝 1) := by
  have he := ((log_ratio 1).comp clock_top).const_mul 6
  simp only [pow_one,mul_zero,Function.comp_def] at he
  have hl := tendsto_const_nhds (x:=(1:ℝ)) |>.sub he
  rw [sub_zero] at hl
  have hm := (axes_top ha).eventually (eventually_gt_atTop 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [hm] with n hn
    have hg : (clock n:ℝ) ≤ 3 * axes s n * depth s n + 6 * digits (clock n) := by
      exact_mod_cast depth_gap hn
    have ht := clock_pos n
    rw [sub_le_iff_le_add,← mul_div_assoc,← add_div,le_div_iff₀ (by positivity),one_mul]
    exact hg
  · filter_upwards [hm,(depth_top ha).eventually (eventually_gt_atTop 0)] with n hn hd
    have ht := clock_pos n
    rw [div_le_iff₀ (by positivity),one_mul]
    have he := (levels_bounds hn).2 hd
    exact_mod_cast (show 3 * axes s n * depth s n ≤ clock n by unfold depth; omega)

theorem large_branch (ha : Complete s) :
    ∀ᶠ n in atTop, 0 < axes s n ∧ 0 < depth s n ∧ side s n ≤ clock n ∧
      rows s n^3 * clock n^2 ≤ bits n ∧
      ∃ lib, s (clock n) (axes s n) = some lib ∧
        program s n = count lib (axes s n) (depth s n) n := by
  filter_upwards [(axes_top ha).eventually (eventually_gt_atTop 0),
    (depth_top ha).eventually (eventually_gt_atTop 0)] with n hm hd
  have h := selected s (clock n) hm
  obtain ⟨lib,hl⟩ := Option.isSome_iff_exists.mp h.2.2
  refine ⟨hm,hd,h.2.1,size_fits (bits_pos n) hm hd,lib,hl,?_⟩
  change s (clock n) (axes s n) = some lib at hl
  simp [program,hm.ne',hd.ne',hl]

#print axioms log_ratio
#print axioms depth_top
#print axioms ratio_top
#print axioms large_branch
end
end Rectangles.Grid.Binary
