import BinaryRatios
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- Recover the literal two logarithms of the statement. -/
namespace Rectangles.Grid.Binary
open Filter Real Rectangles.Subpower
open scoped Topology
noncomputable section

def lb (x : ℝ) := log x / log 2
def inputScale (n : ℕ) := lb n / √(lb (lb n))

lemma log2pos : (0:ℝ) < log 2 := log_pos (by norm_num)

lemma lb_grows : Tendsto lb atTop atTop :=
  tendsto_log_atTop.atTop_div_const log2pos

lemma first_top : Tendsto (fun n : ℕ => lb n) atTop atTop :=
  lb_grows.comp tendsto_natCast_atTop_atTop
lemma second_top : Tendsto (fun n : ℕ => lb (lb n)) atTop atTop :=
  lb_grows.comp first_top

lemma lb_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lb x ≤ lb y :=
  div_le_div_of_nonneg_right (log_le_log hx h) log2pos.le

lemma scale_two {x : ℝ} (hx : 0 < x) : lb (2*x) = 1+lb x := by
  rw [lb,lb,log_mul (by norm_num) hx.ne',add_div,div_self log2pos.ne']

lemma lb_power (k : ℕ) : lb ((2:ℝ)^k) = k := by
  rw [lb,log_pow,mul_div_cancel_right₀ _ log2pos.ne']

lemma first_bounds {n : ℕ} (hn : 0 < n) :
    lb n ≤ bits n ∧ (bits n:ℝ) ≤ lb n + 2 := by
  have he : (n:ℝ) ≤ 2^bits n := by exact_mod_cast inputFits n
  have hl : (2:ℝ)^bits n ≤ 2*(2*n) := by
    rw [← mul_assoc,show (2:ℝ)*2=4 by norm_num]; exact_mod_cast width_upper hn
  constructor
  · exact (lb_mono (by positivity) he).trans_eq (lb_power _)
  · have hh := lb_mono (by positivity) hl
    rw [lb_power,scale_two (by positivity),scale_two (by positivity)] at hh
    linarith

lemma second_bounds {n : ℕ} (hn : 0 < n) (hl : (2:ℝ) ≤ lb n) :
    lb (lb n) ≤ clock n ∧ (clock n:ℝ) ≤ lb (lb n) + 2 := by
  have hb := bits_pos n
  have hh : (bits n:ℝ) ≤ 2^clock n := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (bits n)).le
  have hp := first_bounds hn
  have hz : (2:ℝ)^clock n ≤ 2*(bits n:ℝ) := by exact_mod_cast digits_pow hb
  have ha : (bits n:ℝ) ≤ 2*lb n := by linarith [hp.2]
  have hi : 0 < lb n := by linarith
  constructor
  · exact (lb_mono hi (hp.1.trans hh)).trans_eq (lb_power _)
  · have he := lb_mono (by positivity) (hz.trans (mul_le_mul_of_nonneg_left ha (by norm_num)))
    rw [lb_power,scale_two (by positivity),scale_two hi] at he
    linarith

lemma bounded_gap {f g : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (h : ∀ᶠ n in atTop, g n ≤ f n ∧ f n ≤ g n + 2) :
    Tendsto (fun n => f n/g n) atTop (𝓝 1) := by
  have hh := (hg.const_div_atTop 2).const_add 1
  rw [add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [h,hg.eventually (eventually_gt_atTop 0)] with n he hp
    rw [le_div_iff₀ hp,one_mul]; exact he.1
  · filter_upwards [h,hg.eventually (eventually_gt_atTop 0)] with n he hp
    rw [div_le_iff₀ hp,add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    exact he.2

lemma first_ratio :
    Tendsto (fun n => (bits n:ℝ)/lb n) atTop (𝓝 1) := by
  apply bounded_gap first_top
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact first_bounds hn

lemma second_ratio :
    Tendsto (fun n => (clock n:ℝ)/lb (lb n)) atTop (𝓝 1) := by
  apply bounded_gap second_top
  filter_upwards [eventually_gt_atTop 0,first_top.eventually (eventually_ge_atTop 2)]
    with n hn hh
  exact second_bounds hn hh

theorem input_ratio : Tendsto (fun n => scaleU n/inputScale n) atTop (𝓝 1) := by
  have hh := second_ratio.sqrt
  rw [sqrt_one] at hh
  have he := first_ratio.div hh one_ne_zero
  rw [div_one] at he
  apply he.congr'
  filter_upwards [first_top.eventually (eventually_gt_atTop 0),
    second_top.eventually (eventually_gt_atTop 0)] with n hp hl
  have ht := clock_pos n
  change ((bits n:ℝ)/lb n) / √((clock n:ℝ)/lb (lb n)) = _
  rw [sqrt_div (by positivity),scaleU,inputScale]
  field_simp

lemma beaten : Tendsto (fun n => scaleU n / lb n) atTop (𝓝 0) := by
  have hh := first_ratio.div_atTop
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp clock_top))
  simpa only [Function.comp_def,div_right_comm (bits _:ℝ) (lb _)] using! hh

#print axioms input_ratio
#print axioms beaten
end
end Rectangles.Grid.Binary
