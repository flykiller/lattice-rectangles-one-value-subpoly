import BinaryLoad

namespace Rectangles.Grid.Binary
open Filter Rectangles.Subpower Rectangles.Compact.Boundary
open scoped Topology
noncomputable section

def Reach (s : Attempt) (n j : ℕ) (g : BitGraph (side s n^j)) : Prop :=
  ∃ (x : History (rows s n * rows s n)) (z : Fold.Last (rows s n) (initialBits s n))
    (k : ℕ), Visit (side s n) (depth s n) (Fold.complete n x z) k j g

def Terminal (s : Attempt) (n : ℕ) (g : BitGraph (side s n)) : Prop :=
  Reach s n 1 ((pow_one (side s n)).symm ▸ g)

lemma uncast {u v : ℕ} (h : u=v) (g : BitGraph u) :
    (h ▸ g : BitGraph v).energy = g.energy := by subst v; rfl

variable {s : Attempt} {H : ℝ}

theorem reachable_budget (ha : Complete s) (hH : 0 ≤ H) (h : CrossBound H) :
    ∀ᶠ n in atTop, ∀ j (g : BitGraph (side s n^j)), Reach s n j g →
      density j g ≤ gridCoeff s H n * massUnit s n := by
  filter_upwards [large_branch ha,root_bound ha,clock_top.eventually (log_small 1 22)]
    with n hn hr ht j g hv
  obtain ⟨x,z,k,hh⟩ := hv
  rw [pow_one] at ht
  have hm := hn.1
  have hd := hn.2.1
  have hk := path_length hh hd
  have hw := hh.density_bound hd (side_pos s n) hH h
    (by exact_mod_cast clock_pos n : (1:ℝ) ≤ clock n)
  have he : density (depth s n) (Fold.complete n x z) ≤ startCoeff s n * massUnit s n := by
    rw [← coefficient_identity hm hd]
    exact div_le_div_of_nonneg_right (hr x z) (by positivity)
  have hs : 0 ≤ density (depth s n) (Fold.complete n x z) := density_nonneg _ _
  rw [gridCoeff,mul_assoc,add_mul]
  exact hw.trans (mul_le_mul (path_loss hk ht)
    (add_le_add he (extra_budget hm hH hk)) (add_nonneg hs (by positivity)) (by unfold factorLoss; positivity))

theorem terminal_budget (ha : Complete s) (hH : 0 ≤ H) (h : CrossBound H) :
    ∀ᶠ n in atTop, ∀ (g : BitGraph (side s n)), Terminal s n g →
      (side s n:ℝ)^2 * g.energy / 4 ≤ (gridCoeff s H n/2) * massUnit s n := by
  filter_upwards [reachable_budget ha hH h] with n hh g hg
  have hp := hh 1 _ hg
  rw [density,area2,uncast,Nat.cast_one,div_one,pow_one] at hp
  linarith only [hp]

/-- The constant 96 for each terminal graph. This is uniform in
    the boundary history, last column and all recursive pages. -/
theorem budget_96 {A C : ℝ} (ha : Complete s) (hr : PartitionLaw A C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (g : BitGraph (side s n)), Terminal s n g →
      (side s n:ℝ)^2 * g.energy / (4*scaleU n^2) ≤ (96+ε) * axes s n := by
  obtain ⟨H,hH,h⟩ := crossing_estimate hr
  filter_upwards [terminal_budget ha hH h,
    (grid_limit ha H).eventually (gt_mem_nhds (show (192:ℝ) < 192+2*ε by linarith))]
    with n hh hi g hg
  have hu := scale_pos n
  have hv : gridCoeff s H n / 2 ≤ 96+ε := by linarith
  have hm : 0 ≤ massUnit s n := by unfold massUnit; positivity
  have hx := (hh g hg).trans (mul_le_mul_of_nonneg_right hv hm)
  rw [div_le_iff₀ (by positivity)]
  unfold massUnit at hx
  linarith only [hx]

#print axioms reachable_budget
#print axioms terminal_budget
#print axioms budget_96
end
end Rectangles.Grid.Binary
