import BinarySearch

namespace Rectangles.Grid.Binary
open Filter Finset Cube
open scoped Topology
noncomputable section

def cubeCoeff (s : Attempt) (H : ℝ) (n : ℕ) :=
  (1 + 1/(axes s n:ℝ)) * ((1+5/(side s n:ℝ)) * (gridCoeff s H n / 2) +
    ((clock n:ℝ)^6/scaleU n)^2)

variable {s : Attempt} {H : ℝ}

theorem cube_limit (ha : Complete s) (H : ℝ) :
    Tendsto (cubeCoeff s H) atTop (𝓝 96) := by
  have hm : Tendsto (fun n => 1/(axes s n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (axes_top ha)
  have hk : Tendsto (fun n => 5/(side s n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (side_top ha))
  have hg := (grid_limit ha H).div_const 2
  have h := (hm.const_add 1).mul (((hk.const_add 1).mul hg).add ((plain_small 6).pow 2))
  unfold cubeCoeff
  norm_num at h ⊢
  exact h

lemma overhead_six {n h : ℕ} (hm : 0 < axes s n) (hk : side s n ≤ clock n) (hh : h ≤ clock n) :
    (side s n:ℝ)^9 * (h:ℝ)^2 ≤ ((clock n:ℝ)^6/scaleU n)^2 * massUnit s n := by
  have ht := clock_pos n
  have hu := scale_pos n
  calc
    _ ≤ (clock n:ℝ)^9 * (clock n:ℝ)^2 := by gcongr
    _ = (clock n:ℝ)^11 := by ring
    _ ≤ (clock n:ℝ)^12 :=
      pow_le_pow_right₀ (by exact_mod_cast ht) (by decide)
    _ ≤ (clock n:ℝ)^12 * axes s n :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm)
    _ = _ := by unfold massUnit; field_simp

lemma combine_supply {K m e c h L T B : ℝ} (hk : 0 ≤ K) (hm : 0 ≤ m)
    (he : K^2*e/4 ≤ L*B)
    (hs : 2*c ≤ (1+1/m)*K*((1+5/K)*e + 4*h^2*K^7))
    (hh : K^9*h^2 ≤ T*B) :
    K*c/2 ≤ (1+1/m)*((1+5/K)*L+T)*B := by
  have hc : K*c/2 ≤ (1+1/m)*((1+5/K)*(K^2*e/4)+K^9*h^2) := by
    linarith only [mul_le_mul_of_nonneg_left hs hk]
  apply hc.trans
  rw [mul_assoc (1+1/m) _ B,add_mul _ T B,mul_assoc (1+5/K)]
  gcongr

def SupplyBound (s : Attempt) (n : ℕ) (g v : BitGraph (side s n)) (t : ℕ) :=
  2 * (Drawing.sumSq v:ℝ) ≤
    (1+1/(axes s n:ℝ)) * (side s n:ℝ) * ((1+5/(side s n:ℝ))*g.energy +
      4*(t:ℝ)^2*(side s n:ℝ)^7)

lemma loaded_cubes (ha : Complete s) (hH : 0 ≤ H) (h : CrossBound H) :
    ∀ᶠ n in atTop, ∀ (g : BitGraph (side s n)), Terminal s n g →
      ∀ v t, t ≤ clock n → SupplyBound s n g v t →
      (side s n:ℝ)*Drawing.sumSq v/2 ≤ cubeCoeff s H n * massUnit s n := by
  filter_upwards [large_branch ha,terminal_budget ha hH h] with n hh ht g hg v k hk hv
  exact combine_supply (by positivity) (by positivity) (ht g hg) hv
    (overhead_six hh.1 hh.2.2.1 hk)

#print axioms cube_limit
#print axioms loaded_cubes
end
end Rectangles.Grid.Binary
