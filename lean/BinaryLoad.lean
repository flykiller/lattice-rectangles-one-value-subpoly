import BinaryPath

namespace Rectangles.Grid.Binary
open Filter Rectangles.Subpower Rectangles.Compact.Boundary
open scoped Topology
noncomputable section

lemma small_power {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : 2*k*u ≤ 1) :
    (1+u)^k ≤ 1+2*k*u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at hk ⊢
    rw [pow_succ]
    have hl : 2*k*u ≤ 1 := by linarith
    apply (mul_le_mul_of_nonneg_right (ih hl) (show 0 ≤ 1+u by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right hl hu]

def factorLoss (n : ℕ) := 1 + 22 * ((digits (clock n):ℝ) / clock n)

def startCoeff (s : Attempt) (n : ℕ) :=
  192 * (1+7/(clock n:ℝ))^2 / (3 * (axes s n:ℝ) * depth s n / clock n)

def gridCoeff (s : Attempt) (H : ℝ) (n : ℕ) := factorLoss n *
  (startCoeff s n + H * ((rows s n:ℝ)^2 * (clock n:ℝ)^3 / scaleU n)^2)

def massUnit (s : Attempt) (n : ℕ) := (axes s n:ℝ) * scaleU n ^ 2

lemma mass_pos {s : Attempt} {n : ℕ} (hm : 0 < axes s n) : 0 < massUnit s n :=
  mul_pos (by positivity) (pow_pos (scale_pos n) _)

lemma grid_limit {s : Attempt} (ha : Complete s) (H : ℝ) :
    Tendsto (gridCoeff s H) atTop (𝓝 192) := by
  have ht := ((log_ratio 1).comp clock_top).const_mul 22
  simp only [Function.comp_def,pow_one,mul_zero] at ht
  have hl : Tendsto factorLoss atTop (𝓝 1) := by
    simpa using! ht.const_add 1
  have hu : Tendsto (fun n => 7/(clock n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp clock_top)
  have hc : Tendsto (startCoeff s) atTop (𝓝 192) := by
    simpa using!
      ((((hu.const_add 1).pow 2).const_mul 192).div (ratio_top ha) one_ne_zero)
  simpa using! hl.mul (hc.add (((poly_small ha 3).pow 2).const_mul H))

lemma path_length {s : Attempt} {n k j : ℕ}
    {x : BitGraph (rows s n)} {g : BitGraph (side s n^j)}
    (hv : Visit (side s n) (depth s n) x k j g) (hd : 0 < depth s n) :
    k ≤ digits (clock n) := by
  have hg := (hv.height hd).2.2
  have ht : Nat.clog 2 (depth s n) ≤ digits (clock n) :=
    Nat.clog_le_of_le_pow ((depth_le s n).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (clock n)).le)
  omega

lemma path_loss {n k : ℕ} (hk : k ≤ digits (clock n))
    (ht : 22*digits (clock n) ≤ clock n) :
    (1+11/(clock n:ℝ))^k ≤ factorLoss n := by
  have hp := clock_pos n
  have he : 22*(digits (clock n):ℝ) ≤ clock n := by exact_mod_cast ht
  have hh : (k:ℝ) ≤ digits (clock n) := by exact_mod_cast hk
  apply le_trans (small_power (by positivity) ?_)
  · unfold factorLoss
    field_simp
    linarith
  · field_simp
    linarith

lemma coefficient_identity {s : Attempt} {n : ℕ} (hm : 0 < axes s n) (hd : 0 < depth s n) :
    64 * ((1+7/(clock n:ℝ))*bits n)^2 / depth s n =
      startCoeff s n * massUnit s n := by
  have hp := clock_pos n
  rw [startCoeff,massUnit,scale_sq]
  field_simp
  ring

lemma extra_budget {s : Attempt} {n k : ℕ} {H : ℝ} (hm : 0 < axes s n)
    (hH : 0 ≤ H) (hk : k ≤ digits (clock n)) :
    (k:ℝ)*(H*(rows s n:ℝ)^4*(clock n:ℝ)^4) ≤
      H*((rows s n:ℝ)^2*(clock n:ℝ)^3/scaleU n)^2 * massUnit s n := by
  have ht : 1 ≤ (clock n:ℝ) := by exact_mod_cast clock_pos n
  have hk' : (k:ℝ) ≤ (clock n:ℝ)^2 := by
    exact (show (k:ℝ) ≤ clock n by
      exact_mod_cast (hk.trans (digits_le (clock_pos n)))).trans (by nlinarith)
  have hs : (k:ℝ) ≤ axes s n*(clock n:ℝ)^2 :=
    hk'.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm))
  have hu := scale_pos n
  unfold massUnit
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ H*(rows s n:ℝ)^4)]

#print axioms grid_limit
#print axioms coefficient_identity
#print axioms extra_budget
end
end Rectangles.Grid.Binary
