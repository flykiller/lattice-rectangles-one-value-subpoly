import BinaryLogs

/- The analytic input in its ordinary, unrounded form. The error need
   only hold eventually. All logs below are binary. -/
namespace Rectangles.Grid.Binary
open Filter Finset Real
noncomputable section

def PartitionEstimate : Prop :=
  ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
    |lb (partCount j) - A*√j| ≤ C * lb ((j:ℝ)+2)

lemma ceiling_error (j : ℕ) :
    |(partLog j:ℝ) - lb (partCount j)| ≤ 1 := by
  have hp : 0 < partCount j := Fintype.card_pos
  have ha : (partCount j:ℝ) ≤ 2^partLog j := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (partCount j)
  have hl := (lb_mono (by positivity) ha).trans_eq (lb_power _)
  have hb : (2:ℝ)^Nat.log 2 (partCount j) ≤ partCount j := by
    exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  have hu := lb_mono (by positivity) hb
  rw [lb_power] at hu
  have hc : (partLog j:ℝ) ≤ Nat.log 2 (partCount j) + (1:ℝ) := by
    exact_mod_cast Nat.clog_le_of_le_pow
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (partCount j)).le
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

lemma shift_digits (j : ℕ) : lb ((j:ℝ)+2) ≤ digits (j+1) := by
  have h : (j:ℝ)+2 ≤ 2^digits (j+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j+1)
  exact (lb_mono (by positivity) h).trans_eq (lb_power _)

theorem PartitionEstimate.rounded (hp : PartitionEstimate) :
    ∃ B D, PartitionLaw B D := by
  obtain ⟨A,C,hA,hC,h⟩ := hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let err (j : ℕ) := |(partLog j:ℝ) - A*√j|
  let F := ∑ j ∈ range N, err j
  have hF : 0 ≤ F := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨A^2,C+1+F,one_le_pow₀ hA,by positivity,?_⟩
  intro j
  have hD : (1:ℝ) ≤ digits (j+1) := by
    exact_mod_cast (Nat.succ_pos (Nat.log 2 (j+1)))
  rw [sqrt_mul (by positivity),sqrt_sq (show 0 ≤ A by linarith)]
  rcases lt_or_ge j N with hj|hj
  · have hh : err j ≤ F :=
      single_le_sum (f:=err) (fun _ _ => abs_nonneg _) (mem_range.mpr hj)
    exact hh.trans ((le_add_of_nonneg_left (by positivity : 0 ≤ C+1)).trans
      (le_mul_of_one_le_right (by positivity) hD))
  · apply (abs_sub_le _ (lb (partCount j)) _).trans
    have hu := (hN j hj).trans (mul_le_mul_of_nonneg_left (shift_digits j) hC)
    linarith only [hu,ceiling_error j,hD,mul_nonneg hF (Nat.cast_nonneg (α:=ℝ) (digits (j+1)))]

#print axioms ceiling_error
#print axioms PartitionEstimate.rounded
end
end Rectangles.Grid.Binary
