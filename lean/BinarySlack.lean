import BinaryCubeLoad

namespace Rectangles.Grid.Binary
open Filter Real
open scoped Topology
noncomputable section

def sizeQ (m : ℕ) := Nat.sqrt m / 81
def slack (m : ℕ) := √(41472/(sizeQ m:ℝ))

theorem sizeQ_top : Tendsto sizeQ atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop ((k*81)*(k*81))] with m hm
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 81)).mpr (Nat.le_sqrt.mpr hm)

theorem slack_limit : Tendsto slack atTop (𝓝 0) := by
  have ht : Tendsto (fun m => 41472 / (sizeQ m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp sizeQ_top)
  simpa only [Real.sqrt_zero] using! ht.sqrt

theorem slack_bounds {m : ℕ} (hm : 41472 ≤ sizeQ m) :
    0 ≤ slack m ∧ slack m ≤ 1 ∧ 81*(sizeQ m:ℝ)*(1+slack m) ≤ m*slack m ∧
      41472 ≤ (sizeQ m:ℝ)*(slack m)^2 := by
  let q := (sizeQ m:ℝ)
  let d := slack m
  have hq : 41472 ≤ q := by unfold q; exact_mod_cast hm
  have hp : (0:ℝ) < q := by linarith
  have hd : 0 ≤ d := sqrt_nonneg _
  have hs : d^2 = 41472/q := sq_sqrt (by positivity)
  have he : q*d^2 = 41472 := by rw [hs]; field_simp
  have hu : d ≤ 1 := by
    have hh : 41472/q ≤ 1 := (div_le_one hp).mpr hq
    nlinarith
  have hj : 1 ≤ q*d := by
    have hl := mul_le_mul_of_nonneg_left (show d^2 ≤ d by nlinarith) hp.le
    linarith
  have hk : (81*q)^2 ≤ m := by
    have hn : 81 * sizeQ m ≤ Nat.sqrt m := Nat.mul_div_le _ _
    unfold q
    exact_mod_cast (show (81*sizeQ m)^2 ≤ m by
      rw [pow_two]; exact (Nat.mul_le_mul hn hn).trans (Nat.sqrt_le _))
  refine ⟨hd,hu,?_,he.ge⟩
  change 81*q*(1+d) ≤ m*d
  linarith only [mul_le_mul_of_nonneg_left hu hp.le, mul_le_mul_of_nonneg_right hk hd,
    mul_le_mul_of_nonneg_left hj hp.le,hp]

def sideCoeff (s : Attempt) (H : ℝ) (n : ℕ) :=
  (1+2*slack (axes s n))/2 * √(cubeCoeff s H n)
def sizeW (s : Attempt) (H : ℝ) (n : ℕ) := ⌈sideCoeff s H n * scaleU n⌉₊

lemma sideCoeff_nonneg (s : Attempt) (H : ℝ) (n : ℕ) : 0 ≤ sideCoeff s H n := by
  unfold sideCoeff slack
  positivity

lemma sqrt_coeff : √96 = 4*√6 := by
  rw [show (96:ℝ)=4^2*6 by norm_num,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]

theorem sideCoeff_limit {s : Attempt} (ha : Complete s) (H : ℝ) :
    Tendsto (sideCoeff s H) atTop (𝓝 (2*√6)) := by
  have hh := ((((slack_limit.comp (axes_top ha)).const_mul 2).const_add 1).div_const 2).mul
    (cube_limit ha H).sqrt
  rw [sqrt_coeff,show ((1+(2:ℝ)*0)/2)*(4*√6)=2*√6 by ring] at hh
  exact hh

lemma ceil_ratio {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a))
    (hp : ∀ n, 0 ≤ f n) :
    Tendsto (fun n => (⌈f n*scaleU n⌉₊:ℝ)/scaleU n) atTop (𝓝 a) := by
  have ht : Tendsto (fun n => 1/scaleU n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop scale_top
  have hu := hf.add ht
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hf hu
  · intro n
    exact (le_div_iff₀ (scale_pos n)).mpr (Nat.le_ceil _)
  · intro n
    have hh := (Nat.ceil_lt_add_one (mul_nonneg (hp n) (scale_pos n).le)).le
    rw [div_le_iff₀ (scale_pos n),add_mul,div_mul_cancel₀ _ (scale_pos n).ne']
    exact hh

theorem width_limit {s : Attempt} (ha : Complete s) (H : ℝ) :
    Tendsto (fun n => (sizeW s H n:ℝ)/scaleU n) atTop (𝓝 (2*√6)) :=
  ceil_ratio (sideCoeff_limit ha H) (sideCoeff_nonneg s H)

#print axioms slack_bounds
#print axioms width_limit
end
end Rectangles.Grid.Binary
