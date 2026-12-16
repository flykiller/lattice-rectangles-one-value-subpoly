import BinaryLogs

namespace Rectangles.Grid.Binary
open Filter Real Asymptotics
open scoped Topology
noncomputable section

variable {T f : ℕ → ℕ} {a : ℝ}

lemma Rate.on_input (hf : Rate f a) :
    Tendsto (fun n => (f n:ℝ) / inputScale n) atTop (𝓝 a) := by
  unfold Rate at hf
  have ht := hf.mul input_ratio
  rw [mul_one] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n => div_mul_div_cancel₀ (scale_pos n).ne'

lemma Rate.on_log (hf : Rate f a) :
    Tendsto (fun n => (f n:ℝ) / lb n) atTop (𝓝 0) := by
  unfold Rate at hf
  have ht := hf.mul beaten
  rw [mul_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n => div_mul_div_cancel₀ (scale_pos n).ne'

def HasBound (T : ℕ → ℕ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (T n:ℝ) ≤ (2:ℝ)^((a+ε)*inputScale n)

def SubpowerTime (T : ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → (fun n : ℕ => (T n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)^ε)

theorem Rate.upper (hf : Rate f a) (hc : ∀ᶠ n in atTop, T n ≤ 2^f n) :
    HasBound T a := by
  intro ε hε
  filter_upwards [hc,hf.on_input.eventually (gt_mem_nhds (show a < a+ε by linarith)),
    first_top.eventually (eventually_gt_atTop 0),
    second_top.eventually (eventually_gt_atTop 0)] with n ht hh hp hl
  have h : 0 < inputScale n := by unfold inputScale; positivity
  have hi : (T n:ℝ) ≤ 2^f n := by exact_mod_cast ht
  apply hi.trans
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_lt_iff₀ h).mp hh).le

lemma smaller_power (hf : Rate f a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (2:ℝ)^f n ≤ (n:ℝ)^ε := by
  filter_upwards [hf.on_log.eventually (gt_mem_nhds hε),
    first_top.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hh hp hn
  have hi := (div_lt_iff₀ hp).mp hh
  rw [lb,← mul_div_assoc,lt_div_iff₀ log2pos] at hi
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow (by positivity)]
  exact hi.le

theorem Rate.subpower (hf : Rate f a) (hc : ∀ᶠ n in atTop, T n ≤ 2^f n) :
    SubpowerTime T := by
  intro ε hε
  have he : 0 < ε/2 := by positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-(ε/2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop
  have hr : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ)^ε := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  rw [isLittleO_iff_tendsto' (hr.mono fun _ h e => (h.ne' e).elim)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact hr.mono fun n h => div_nonneg (Nat.cast_nonneg _) h.le
  · filter_upwards [hc,smaller_power hf he,eventually_gt_atTop 0] with n h hn hp
    have hu : (T n:ℝ) ≤ 2^f n := by exact_mod_cast h
    change (T n:ℝ) / (n:ℝ)^ε ≤ (n:ℝ)^(-(ε/2))
    rw [show -(ε/2) = ε/2-ε by ring,Real.rpow_sub (by positivity)]
    exact div_le_div_of_nonneg_right (hu.trans hn) (by positivity)

#print axioms Rate.on_input
#print axioms Rate.upper
#print axioms Rate.subpower
end
end Rectangles.Grid.Binary
