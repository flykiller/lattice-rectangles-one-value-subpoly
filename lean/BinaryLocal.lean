import BinaryGroups

namespace Rectangles.Grid.Binary
open Filter Finset Real Cube
open scoped Topology
noncomputable section

def localCoeff (s : Attempt) (n : ℕ) := 64 * (axes s n:ℝ) / √(side s n:ℝ)
def localBits (s : Attempt) (n : ℕ) := ⌈localCoeff s n * scaleU n⌉₊

variable {s : Attempt} {H : ℝ}

theorem local_limit (ha : Complete s) :
    Tendsto (fun n => (localBits s n:ℝ) / scaleU n) atTop (𝓝 0) := by
  apply ceil_ratio (f:=localCoeff s)
  · have hh := ((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)).comp
      (axes_top ha)).sqrt.const_mul 64
    simp only [Function.comp_def,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),
      Real.sqrt_zero,mul_zero,← mul_div_assoc] at hh
    unfold localCoeff side
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    exact hh
  · intro n; unfold localCoeff; positivity

lemma local_fit {n x : ℕ}
    (h : (x:ℝ)^2*side s n ≤ 4096*(axes s n:ℝ)^2*scaleU n^2) :
    x ≤ localBits s n := by
  have hp := scale_pos n
  have hk : (0:ℝ) < side s n := by exact_mod_cast side_pos s n
  suffices (x:ℝ) ≤ localCoeff s n * scaleU n from by
    exact_mod_cast this.trans (Nat.le_ceil _)
  rw [localCoeff,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hk.le]
  linarith only [h]

lemma volume_algebra {V N E z k j m U : ℝ}
    (hn : 0 < N) (hm : 1 ≤ m) (hk : 0 ≤ k) (hz : 0 ≤ z)
    (hv : V^2 ≤ z*N*(2*E)) (he : N^2*E ≤ 400*m*U^2*j)
    (hs : j*k*z ≤ 3*N) :
    V^2*k ≤ 4096*m^2*U^2 := by
  apply le_of_mul_le_mul_left _ hn
  have hp : 0 ≤ m := by linarith
  have h1 := mul_le_mul_of_nonneg_left hv (show 0 ≤ N*k by positivity)
  have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ z*k by positivity)
  have h3 := mul_le_mul_of_nonneg_right hs (show 0 ≤ m*U^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left hm (show 0 ≤ N*m*U^2 by positivity)
  linarith only [h1,h2,h3,h4,show 0 ≤ N*m*U^2 by positivity]

lemma volume_fit {n j : ℕ} (hm : 0 < axes s n) (hj : 0 < j) (g : BitGraph (side s n^j))
    (he : density j g ≤ 200 * massUnit s n)
    (z : Finset (Fin (side s n^j))) (hs : j*side s n*z.card ≤ 3*side s n^j) :
    volume g z ≤ localBits s n := by
  have hp := side_pos s n
  have hn : (0:ℝ) < ((side s n^j:ℕ):ℝ) := by positivity
  have hj' : 0 < (j:ℝ) := by positivity
  rw [density,area2,div_le_iff₀ hj',massUnit] at he
  apply local_fit
  apply volume_algebra (E:=(g.energy:ℝ)) (z:=(z.card:ℝ)) (j:=(j:ℝ)) hn
    (by exact_mod_cast hm) (by positivity) (by positivity)
  · exact_mod_cast volume_power g z
  · linarith only [he]
  · exact_mod_cast hs

lemma surrounding_fit (ha : Complete s) (hH : 0 ≤ H) (h : CrossBound H) :
    ∀ᶠ n in atTop, ∀ j (g : BitGraph (side s n^j)), Reach s n j g →
      surrounding (side s n) j g ≤ localBits s n := by
  filter_upwards [large_branch ha,(side_top ha).eventually (eventually_ge_atTop 2),
    reachable_budget ha hH h,
    (grid_limit ha H).eventually (gt_mem_nhds (by norm_num : (192:ℝ) < 200))]
    with n hn hk hh ht j g hr
  have he := (hh j g hr).trans (mul_le_mul_of_nonneg_right ht.le (mass_pos hn.1).le)
  obtain ⟨x,z,k,hh'⟩ := hr
  have hj := (hh'.height hn.2.1).1
  exact surrounding_le g (hh'.loopless (fun e => e.1.property)) hk hj
    (volume_fit hn.1 hj g he)

lemma converted_fit (ha : Complete s) (H : ℝ) :
    ∀ᶠ n in atTop, ∀ (v : BitGraph (side s n)) (_ : Drawing v (axes s n)),
      GoodCube s H n v → maxPin v ≤ localBits s n := by
  filter_upwards [(cube_limit ha H).eventually (gt_mem_nhds
    (by norm_num : (96:ℝ) < 100))] with n hh v d hg
  have hm : 0 ≤ massUnit s n := by unfold massUnit; positivity
  have he := hg.trans (mul_le_mul_of_nonneg_right hh.le hm)
  unfold massUnit at he
  apply Finset.sup_le
  intro i _
  have hx : (pins v i:ℝ)^2 ≤ (axes s n:ℝ)*(2*Drawing.sumSq v) := by
    exact_mod_cast cube_pin v d i
  apply local_fit
  linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) (side s n)),
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (axes s n)),
    show 0 ≤ (axes s n:ℝ)^2*scaleU n^2 by positivity]

#print axioms local_limit
#print axioms surrounding_fit
#print axioms converted_fit
end
end Rectangles.Grid.Binary
