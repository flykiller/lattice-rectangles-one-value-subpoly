import BinarySmall

/- The only analytic input for the crossing ranks is the
   Hardy–Ramanujan estimate for the ordinary partition function.
   We state it for ceiling binary logarithms to include the padding. -/
namespace Rectangles.Grid.Binary
open Filter Finset Real
open scoped Classical
noncomputable section

def partLog (j : ℕ) := Nat.clog 2 (partCount j)
def rankLog (d j : ℕ) := Nat.clog 2 (ranks d j)

structure PartitionLaw (A C : ℝ) : Prop where
  factor : 1 ≤ A
  error : 0 ≤ C
  bound : ∀ j : ℕ, |(partLog j:ℝ) - √(A*j)| ≤ C * digits (j+1)

lemma rank_log_le (d j : ℕ) :
    ∃ k ≤ j, rankLog d j ≤ digits (j+1) + partLog k := by
  obtain ⟨k,hk,h⟩ := exists_max_image (Icc (j-d) j) partCount
    ⟨j,mem_Icc.mpr ⟨Nat.sub_le _ _,le_rfl⟩⟩
  refine ⟨k,(mem_Icc.mp hk).2,Nat.clog_le_of_le_pow ?_⟩
  rw [pow_add]
  calc
    ranks d j ≤ ∑ _ ∈ Icc (j-d) j, partCount k := sum_le_sum h
    _ = (j+1-(j-d))*partCount k := by rw [sum_const,Nat.card_Icc,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul ((Nat.sub_le _ _).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (j+1)).le)
        (Nat.le_pow_clog (by decide) _)

lemma prior_log {a j : ℕ} (hj : j < level a) : partLog j ≤ a := by
  apply Nat.clog_le_of_le_pow
  exact le_of_not_ge (fun h => (least h).not_gt hj)

variable {A C : ℝ}

def loss (C : ℝ) (j : ℕ) := (C+1)*digits (j+1)

lemma loss_bound (hr : PartitionLaw A C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j : ℕ, loss C j ^ 4 ≤ D*(A*j+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (log_small 4 1)
  let d := (N:ℝ)^4 + 1
  have hd : 0 ≤ d := by unfold d; positivity
  have hp := hr.factor
  refine ⟨1 + (C+1)^4*d,le_add_of_nonneg_right (by positivity),?_⟩
  intro j
  have h : (digits (j+1):ℝ)^4 ≤ d*(j+1:ℝ) := by
    rcases le_total N (j+1) with hk|hk
    · have hq : (digits (j+1):ℝ)^4 ≤ j+1 := by
        exact_mod_cast (show digits (j+1)^4 ≤ j+1 by simpa using hN _ hk)
      apply hq.trans
      exact le_mul_of_one_le_left (by positivity) (by unfold d; exact le_add_of_nonneg_left (by positivity))
    · have hq : (digits (j+1):ℝ) ≤ N := by
        exact_mod_cast (digits_le (Nat.succ_pos j)).trans hk
      apply (pow_le_pow_left₀ (by positivity) hq 4).trans
      apply le_trans (show (N:ℝ)^4 ≤ d from le_add_of_nonneg_right zero_le_one)
      exact le_mul_of_one_le_right hd (by simp)
  have hj : (j:ℝ)+1 ≤ A*j+1 :=
    add_le_add_left (le_mul_of_one_le_left (by positivity) hp) _
  rw [loss,mul_pow]
  calc
    _ ≤ (C+1)^4*(d*((j:ℝ)+1)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((C+1)^4*d)*((j:ℝ)+1) := by ring
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one) hj (by positivity) (by positivity)

lemma above_rank (hr : PartitionLaw A C) (d j : ℕ) :
    (rankLog d j:ℝ) ≤ √(A*j) + loss C j := by
  obtain ⟨k,hk,h⟩ := rank_log_le d j
  have hp : 0 ≤ A := le_trans zero_le_one hr.factor
  have hc := hr.error
  have ht := (abs_le.mp (hr.bound k)).2
  have hl : (digits (k+1):ℝ) ≤ digits (j+1) :=
    by exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right (Nat.succ_le_succ hk))
  have hs : √(A*k) ≤ √(A*j) := by gcongr
  have he : (rankLog d j:ℝ) ≤ digits (j+1) + (partLog k:ℝ) := by exact_mod_cast h
  unfold loss
  linarith only [hs,mul_le_mul_of_nonneg_left hl hc,ht,he]

lemma below_level (hr : PartitionLaw A C) {a j : ℕ} (hj : j < level a) :
    √(A*j) ≤ a + loss C j := by
  have hl : (partLog j:ℝ) ≤ a := by exact_mod_cast prior_log hj
  unfold loss
  linarith only [hl,(abs_le.mp (hr.bound j)).1,Nat.cast_nonneg (α:=ℝ) (digits (j+1))]

#print axioms above_rank
#print axioms loss_bound
#print axioms below_level
end
end Rectangles.Grid.Binary
