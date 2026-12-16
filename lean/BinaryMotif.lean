import BinarySupply
import BinaryLogs

namespace Rectangles.Grid.Binary.CubeCode
open Finset Filter Cube
open scoped Classical
noncomputable section

/-- The comparison at the cube, stated with ordered endpoints on both
    sides. The variable f represents squared distances. -/
def Comparison (m : ℕ) : Prop :=
  ∀ f : Point m → Point m → ℝ, (∀ x, f x x = 0) → Four f →
    2*completeMass f ≤ (2:ℝ)^m*cubeMass f

/-- External fixed-motif conversion over the rationals, restricted to
    this family of graphs. C and d are independent of all bit lengths. -/
def Conversion : Prop :=
  ∀ m : ℕ, 0 < m → Comparison m →
    ∀ ε : ℝ, 0 < ε → ∃ C d : ℕ,
    ∀ (b : Demand m) (M : ℕ), (∀ i, b i ≤ M) →
      ∃ (r : ℕ) (v : Data b r ℚ), 0 < r ∧ r ≤ C*(M+1)^d ∧
        (identity 1 v id).checked ∧
        ∀ a, 2 * norm2 (v a).1 ≤ (1+ε) * ((2^m:ℕ):ℝ) * norm2 b + C

lemma fits_rank (C P d : ℕ) :
    ∀ᶠ h : ℕ in atTop, C * (h*P+1)^d ≤ 2^h := by
  let L := C*(P+1)^d
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d
    (by norm_num : (1:ℝ) < 2)).const_mul (L:ℝ)
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with h hh hl
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hl
  have hu : L*h^d ≤ 2^h := by exact_mod_cast hl.le
  calc
    _ ≤ C*((P+1)*h)^d := by gcongr; nlinarith
    _ = L*h^d := by rw [mul_pow,← mul_assoc]
    _ ≤ _ := hu

variable {m : ℕ} (z : Profile (2^m))

lemma size_lower (h : ℕ) :
    (h:ℝ)^2 ≤ norm2 (slotsFor h z) := by
  obtain ⟨i,hi⟩ := z.property
  have hv : h ≤ slotsFor h z i := by
    rw [slotsFor,hi]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have he : (h:ℝ) ≤ slotsFor h z i := by exact_mod_cast hv
  exact (pow_le_pow_left₀ (by positivity) he 2).trans
    (single_le_sum (f:=fun i => (slotsFor h z i:ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i))

lemma fits_energy (hm : 0 < m) {C h : ℕ} (hh : 2*m*C ≤ h) :
    (1+1/(2*(m:ℝ)))*((2^m:ℕ):ℝ)*norm2 (slotsFor h z) + C ≤
      (1+1/(m:ℝ))*((2^m:ℕ):ℝ)*norm2 (slotsFor h z) := by
  let B := ((2^m:ℕ):ℝ)*norm2 (slotsFor h z)
  have hh' : 2*(m:ℝ)*C ≤ B := by
    calc
      _ ≤ (h:ℝ)^2 := by exact_mod_cast hh.trans (Nat.le_self_pow (by decide : 2 ≠ 0) h)
      _ ≤ norm2 (slotsFor h z) := size_lower z h
      _ ≤ B := le_mul_of_one_le_left ((sq_nonneg _).trans (size_lower z h))
        (by exact_mod_cast Nat.one_le_pow m 2 (by decide))
  rw [mul_assoc,mul_assoc]
  change (1+1/(2*(m:ℝ)))*B+C ≤ (1+1/(m:ℝ))*B
  field_simp
  linarith

#print axioms fits_rank
#print axioms fits_energy
end
end Rectangles.Grid.Binary.CubeCode
