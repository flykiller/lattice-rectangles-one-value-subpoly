import BinarySlack

namespace Rectangles.Grid.Binary
open Filter Real Rectangles.Subpower Cube.Drawing
open scoped Topology
noncomputable section

def principal := 9*√6/2
def exponent (m : ℕ) := (9:ℝ)/4 + 1/(m:ℝ)
def productCoeff (s : Attempt) (H : ℝ) (n : ℕ) :=
  exponent (axes s n) * ((sizeW s H n:ℝ)/scaleU n) + 3*((clock n:ℝ)/scaleU n)
def productBits (s : Attempt) (H : ℝ) (n : ℕ) :=
  ⌈productCoeff s H n * scaleU n⌉₊
def treeBits (s : Attempt) (H : ℝ) (n : ℕ) :=
  productBits s H n + 10 * clock n

variable {s : Attempt} {H : ℝ}

lemma product_limit (ha : Complete s) (H : ℝ) :
    Tendsto (productCoeff s H) atTop (𝓝 principal) := by
  have hm : Tendsto (fun n => 1/(axes s n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (axes_top ha)
  have he := ((hm.const_add (9/4)).mul (width_limit ha H)).add ((plain_small 1).const_mul 3)
  simp only [pow_one] at he
  rw [show (9/4+0)*(2*√6)+3*0 = principal by unfold principal; ring] at he
  exact he

theorem leading_limit (ha : Complete s) (H : ℝ) :
    Tendsto (fun n => (treeBits s H n:ℝ)/scaleU n) atTop (𝓝 (9*√6/2)) := by
  have hl := ceil_ratio (product_limit ha H) (fun n => by
    have := scale_pos n
    unfold productCoeff exponent
    positivity)
  have hh := hl.add ((plain_small 1).const_mul 10)
  simp only [mul_zero,add_zero,pow_one] at hh
  simp only [treeBits,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_assoc (10:ℝ)]
  exact hh

lemma ceil_min {a b k : ℕ} (hb : 0 < b) (h : a ≤ k*b) : ceilQuot a b ≤ k := by
  by_contra! h'
  have hu := (round_spec (a:=a) hb).2
  have hk := Nat.mul_le_mul_right b (show k+1 ≤ ceilQuot a b from h')
  rw [add_mul,one_mul] at hk
  omega

lemma product_fits {n : ℕ} (hm : 0 < axes s n)
    (b : Grid.Fast.SquareBlock (axes s n)) (hh : b.h ≤ clock n) :
    depthBits b (sizeW s H n) ≤ productBits s H n := by
  have h := Nat.le_ceil (productCoeff s H n * scaleU n)
  have hu := scale_pos n
  have hp : exponent (axes s n) * sizeW s H n + 3*clock n ≤ (productBits s H n:ℝ) := by
    apply le_trans _ h
    rw [productCoeff,add_mul,mul_assoc,mul_assoc,div_mul_cancel₀ _ hu.ne',
      div_mul_cancel₀ _ hu.ne']
  have hh' : (b.h:ℝ) ≤ clock n := by exact_mod_cast hh
  have hx : (9*(axes s n:ℝ)+4)*sizeW s H n+12*axes s n*b.h ≤
      productBits s H n * (4*(axes s n:ℝ)) := by
    have he := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 4*(axes s n:ℝ))
    have hm' : 0 < (axes s n:ℝ) := by positivity
    apply le_trans _ he
    unfold exponent
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hh' hm'.le]
  apply ceil_min (by positivity : 0 < 4*axes s n)
  exact_mod_cast hx

lemma scale_le (n : ℕ) : scaleU n ≤ bits n := by
  have ht : (1:ℝ) ≤ clock n := by exact_mod_cast clock_pos n
  have hs : 1 ≤ √(clock n:ℝ) := by simpa using Real.sqrt_le_sqrt ht
  exact div_le_self (by positivity) hs

lemma width_eventually (ha : Complete s) (H : ℝ) :
    ∀ᶠ n in atTop, sizeW s H n ≤ 5*bits n := by
  have hh : 2*√6 < 5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  filter_upwards [(width_limit ha H).eventually (gt_mem_nhds hh)] with n h
  have hu := (div_lt_iff₀ (scale_pos n)).mp h
  exact_mod_cast hu.le.trans (mul_le_mul_of_nonneg_left (scale_le n) (by norm_num : (0:ℝ) ≤ 5))

lemma coeff_bits {W t K D B : ℕ}
    (ht : 1 ≤ t) (hk : K ≤ t) (hd : D ≤ t) (hb : B ≤ 2^t) (hw : W ≤ 5*B) :
    (K-1)*(8+W*(6*D+9)) ≤ 2^(10*t) := by
  have hm : t ≤ 2^t := (Nat.lt_two_pow_self (n:=t)).le
  have hu : 6*D+9 ≤ 15*2^t := by omega
  have hs : 8 ≤ 8*2^t*2^t := by
    have h := Nat.two_pow_pos t
    nlinarith
  calc
    _ ≤ 2^t * (8*2^t*2^t + 5*2^t*(15*2^t)) := by
      exact Nat.mul_le_mul (by omega) (Nat.add_le_add hs (Nat.mul_le_mul (by omega) hu))
    _ = 83*(2^t)^3 := by ring
    _ ≤ 2^7*(2^t)^3 := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(7+t*3) := by rw [← pow_mul,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem tree_fits (ha : Complete s) (H : ℝ) :
    ∀ᶠ n in atTop, ∀ b : Book (axes s n), b.short (clock n) →
      costCap b.block (sizeW s H n) ≤ 2^(treeBits s H n) := by
  filter_upwards [large_branch ha,width_eventually ha H] with n hh hw b hb
  have hd := product_fits (H:=H) hh.1 b.block hb.1
  have hc := coeff_bits (clock_pos n) hh.2.2.1 hb.2.1
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (bits n)).le hw
  rw [costCap,allowance,← mul_assoc,treeBits,add_comm (productBits s H n),pow_add]
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide) hd)

#print axioms leading_limit
#print axioms product_fits
#print axioms tree_fits
end
end Rectangles.Grid.Binary
