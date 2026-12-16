import BinaryPairs
import BinarySmall

namespace Rectangles.Grid.Binary
open Finset Rectangles.Subpower Rectangles.Compact Rectangles.Compact.Boundary
open scoped Classical
noncomputable section

lemma initial_length {r b : ℕ} (n : ℕ) (x : History (r*r)) (z : Fold.Last r b)
    {i j : Fin r} (h : i ≠ j) :
    (Fold.complete n x z).width i j = 16 * Network.width r b := by
  let a : Fold.Off r := ⟨(i,j),h⟩
  let c : Fold.Off r := ⟨(j,i),h.symm⟩
  have he (e : Fold.Off r) :
      (if joins e.val.1 e.val.2 i j then (1:ℕ) else 0) =
        (if e=a then 1 else 0) + (if e=c then 1 else 0) := by
    simp only [joins,a,c,Subtype.ext_iff,Prod.ext_iff]
    grind
  rw [width_sum]
  change (∑ e : Fold.Strands r b, if joins e.1.val.1 e.1.val.2 i j then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [he,sum_const,nsmul_eq_mul,← mul_sum,
    sum_add_distrib,Fintype.sum_ite_eq']
  change (univ : Finset (Fin (Fold.size r b))).card * (1+1) = _
  rw [card_univ,Fintype.card_fin,Fold.size]
  ring

def area2 {r : ℕ} (g : BitGraph r) := (r:ℝ)^2 * g.energy / 2

lemma area_nonneg {r : ℕ} (g : BitGraph r) : 0 ≤ area2 g := by
  unfold area2
  positivity

theorem initial_area {r b : ℕ} (n : ℕ) (x : History (r*r)) (z : Fold.Last r b) :
    area2 (Fold.complete n x z) ≤ 64 * ((r:ℝ)^2 * Network.width r b)^2 := by
  have hi : (Fold.complete n x z).energy =
      Fintype.card (Pair r) * (16 * Network.width r b)^2 := by
    rw [energy_pairs]
    simp_rw [fun p : Pair r => initial_length n x z p.property.ne]
    rw [sum_const,card_univ,smul_eq_mul]
  have hc : 2 * (Fintype.card (Pair r):ℝ) ≤ (r:ℝ)^2 := by
    exact_mod_cast (show 2 * Fintype.card (Pair r) ≤ r^2 from
      (Nat.le_add_left _ r).trans (count_pairs r).le)
  rw [area2,hi]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ (r:ℝ)^2 * (Network.width r b:ℝ)^2)]

lemma width_budget {B t r : ℕ} (ht : t = digits B) (ht' : 2 ≤ t)
    (hr : 0 < r) (hf : r^3 * t^2 ≤ B) :
    t * (r^2 * Network.width r (digitBits B r)) ≤ (t+7)*B := by
  have hi : r ≤ r^2 := by nlinarith
  have hj : r^2 ≤ r^3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hr
  have hk : 4 ≤ t^2 := by nlinarith
  have hm := Nat.mul_le_mul (hi.trans hj) hk
  have hu : sampleBits r ≤ t := by
    rw [ht]
    exact Nat.succ_le_succ (Nat.log_mono_right (by omega : 2*r+1 ≤ B))
  have hz : r^2 * digitBits B r ≤ B + 6*r^2*t := by
    rw [digitBits,mul_max]
    apply max_le
    · have he : 2*sampleBits r + 3 ≤ 6*t := by omega
      refine (Nat.mul_le_mul_left _ he).trans ?_
      rw [← mul_assoc,mul_comm (r^2)]
      omega
    · have he := (round_spec (a:=B) (by positivity : 0 < r*r)).2
      rw [pow_two,mul_comm (r*r)]
      unfold ceilQuot at he
      have hh := Nat.mul_le_mul_left (r*r) (show 1 ≤ 6*t by omega)
      rw [mul_one,← mul_assoc,mul_comm (r*r) 6] at hh
      omega
  calc
    _ = t*(r^2 * digitBits B r + r^3 * sampleBits r) := by unfold Network.width; ring
    _ ≤ t*(B+6*r^3*t+r^3*t) := by
      apply Nat.mul_le_mul_left
      exact Nat.add_le_add (hz.trans (by gcongr)) (Nat.mul_le_mul_left _ hu)
    _ = t*B + 7*(r^3*t^2) := by ring
    _ ≤ t*B + 7*B := by gcongr
    _ = _ := by ring

def initialBits (s : Attempt) (n : ℕ) := digitBits (bits n) (rows s n)

theorem root_bound {s : Attempt} (ha : Complete s) :
    ∀ᶠ n in Filter.atTop, ∀ (x : History (rows s n * rows s n))
      (z : Fold.Last (rows s n) (initialBits s n)),
      area2 (Fold.complete n x z) ≤ 64 * ((1+7/(clock n:ℝ))*bits n)^2 := by
  filter_upwards [large_branch ha,clock_top.eventually (Filter.eventually_ge_atTop 2)]
    with n hn ht x z
  apply (initial_area n x z).trans
  have he := width_budget rfl ht (rows_pos s n) hn.2.2.2.1
  have hm : (clock n:ℝ) * ((rows s n:ℝ)^2 * Network.width (rows s n) (initialBits s n))
      ≤ (clock n+7:ℝ)*bits n := by unfold initialBits; exact_mod_cast he
  have hp : (0:ℝ) < clock n := by positivity
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  apply le_of_mul_le_mul_left _ hp
  convert hm using 1
  field_simp

#print axioms initial_length
#print axioms initial_area
#print axioms width_budget
#print axioms root_bound
end
end Rectangles.Grid.Binary
