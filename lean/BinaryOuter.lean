import BinaryPages

namespace Rectangles.Grid.Binary
open Filter Finset Rectangles.Subpower Rectangles.Compact
open scoped Topology
noncomputable section

def rowBits (s : Attempt) (n : ℕ) :=
  rows s n * Network.width (rows s n) (initialBits s n)

def outerBits (s : Attempt) (n : ℕ) := 6 * (rows s n)^2 + 4*rowBits s n

abbrev HistoryAt (s : Attempt) (n : ℕ) := Boundary.History (rows s n * rows s n)
abbrev LastAt (s : Attempt) (n : ℕ) := Fold.Last (rows s n) (initialBits s n)

variable {s : Attempt}

theorem last_count (s : Attempt) (n : ℕ) :
    Fintype.card (LastAt s n) = 2^(4*rowBits s n) := by
  simp only [LastAt,Fold.Last,Fold.Letter,Network.Band,Word,
    Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,← pow_add,← pow_mul,rowBits]
  congr 1
  ring

theorem outer_count (s : Attempt) (n : ℕ) :
    Fintype.card (HistoryAt s n) * Fintype.card (LastAt s n) ≤ 2^outerBits s n := by
  rw [last_count,Boundary.history_count,← pow_add,outerBits,pow_two]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma rows_budget (ha : Complete s) :
    ∀ᶠ n in atTop, rows s n * rowBits s n ≤ 8*bits n := by
  filter_upwards [large_branch ha,clock_top.eventually (eventually_ge_atTop 2)] with n hn ht
  have he := width_budget (t:=clock n) rfl ht (rows_pos s n) hn.2.2.2.1
  apply Nat.le_of_mul_le_mul_left _ (clock_pos n)
  rw [rowBits,initialBits,← mul_assoc (rows s n),← pow_two]
  exact he.trans (by
    rw [← mul_assoc (clock n) 8]
    exact Nat.mul_le_mul_right _ (by omega))

theorem row_limit (ha : Complete s) :
    Tendsto (fun n => (rowBits s n:ℝ) / scaleU n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 8/(clock n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp clock_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => div_nonneg (by positivity) (scale_pos n).le)
  filter_upwards [rows_budget ha,rows_dom ha 2] with n hh hk
  have hp := clock_pos n
  have he : (clock n:ℝ)^2*rowBits s n ≤ 8*bits n := by
    exact_mod_cast (Nat.mul_le_mul_right (rowBits s n) hk).trans hh
  rw [div_le_div_iff₀ (scale_pos n) (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (clock n:ℝ))
  linarith only [he,scale_floor n]

theorem outer_limit (ha : Complete s) :
    Tendsto (fun n => (outerBits s n:ℝ) / scaleU n) atTop (𝓝 0) := by
  have hh := ((poly_small ha 0).const_mul 6).add ((row_limit ha).const_mul 4)
  simp only [pow_zero,mul_one,mul_zero,add_zero] at hh
  simp only [outerBits,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,add_div,
    mul_div_assoc (6:ℝ),mul_div_assoc (4:ℝ)]
  exact hh

def nodeBits (s : Attempt) (n : ℕ) := (pageBits s n + 1) * clock n

theorem node_limit (ha : Complete s) :
    Tendsto (fun n => (nodeBits s n:ℝ)/scaleU n) atTop (𝓝 0) := by
  have he := ((poly_small ha 2).const_mul 3).add (plain_small 1)
  simp only [pow_one,mul_zero,add_zero] at he
  apply he.congr'
  refine Eventually.of_forall fun n => ?_
  unfold nodeBits pageBits
  push_cast
  ring

#print axioms outer_count
#print axioms row_limit
#print axioms outer_limit
#print axioms node_limit
end
end Rectangles.Grid.Binary
