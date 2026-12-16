import BinaryRanks

namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

variable {n R S : ℕ} (g : BitGraph n) (hn : n=R*S)
    (p : ((layout g hn).spread g).d.Pages)

lemma port_total {t H : ℝ} (hH : 0 ≤ H) (h : CrossBound H) (ht : 1 ≤ t) :
    (quad (first (layout g hn) g p):ℝ) + quad (second (layout g hn) g p) ≤
      2*((1+11/t)*cross2 (layout g hn) g + (n:ℝ)^2*(H*t^4)) := by
  let u := layout g hn
  let b := first u g p
  let c := second u g p
  let v (i : Pair R) (j : Pair S) := (diagonal u g i j true:ℝ)^2 +
    (diagonal u g i j false:ℝ)^2
  have hh : ∑ i, ∑ j, ((b i j:ℝ)^2+(c j i:ℝ)^2) ≤
      ∑ i, ∑ j, 2*((1+11/t)*v i j + H*t^4) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => port_estimate g hn p hH h ht i j
  have hc : (Fintype.card (Pair R):ℝ) * Fintype.card (Pair S) ≤ (n:ℝ)^2 := by
    have hu : ∀ k, Fintype.card (Pair k) ≤ k^2 := fun k => by have := count_pairs k; omega
    exact_mod_cast (Nat.mul_le_mul (hu R) (hu S)).trans_eq (by rw [hn,mul_pow])
  have he : (cross2 u g:ℝ) = ∑ i, ∑ j, v i j := by simp [v,cross2]
  change (quad b:ℝ) + quad c ≤ 2*((1+11/t)*cross2 u g + _)
  rw [he]
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at hh
  simp only [quad,Nat.cast_sum,Nat.cast_pow]
  conv_lhs => rhs; rw [sum_comm]
  apply hh.trans
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ H*t^4)]

lemma area_sum {t H : ℝ} (hH : 0 ≤ H) (h : CrossBound H) (ht : 1 ≤ t) :
    area2 ((alongRows (layout g hn) g).merged p) +
    area2 ((alongCols (layout g hn) g).merged p) ≤
      (1+11/t)*area2 g + H*(n:ℝ)^4*t^4 := by
  let u := layout g hn
  let x := (alongRows u g).merged p
  let y := (alongCols u g).merged p
  let D := quad (directR u g)+quad (directS u g)
  let M := quad (first u g p)+quad (second u g p)
  have he : 2*((R:ℝ)^2*x.energy+(S:ℝ)^2*y.energy) ≤ (n:ℝ)^2*(2*D+M) := by
    exact_mod_cast children u g p hn
  have hv : (g.energy:ℝ) = (D:ℝ)+cross2 u g := by exact_mod_cast grid_energy u g
  have ht' : 0 < t := by linarith
  have hm : (M:ℝ) ≤ 2*((1+11/t)*cross2 u g + (n:ℝ)^2*(H*t^4)) := by
    rw [show M = _ from rfl, Nat.cast_add]
    exact port_total g hn p hH h ht
  have hw : 2*(D:ℝ)+M ≤ 2*((1+11/t)*g.energy + (n:ℝ)^2*(H*t^4)) := by
    rw [hv]
    linarith only [hm,show (0:ℝ) ≤ 11/t*D by positivity]
  change area2 x + area2 y ≤ _
  unfold area2
  linarith only [he.trans (mul_le_mul_of_nonneg_left hw (sq_nonneg _)),
    show 0 ≤ H*(n:ℝ)^4*t^4 by positivity]

lemma row_test (x : BitGraph R) (y : BitGraph S) (a b : ℕ) :
    takeRows a b x y ↔ (b:ℝ) * area2 x ≤ a * area2 y := by
  rw [takeRows,area2,area2,mul_div_assoc',mul_div_assoc',
    div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),← mul_assoc,← mul_assoc]
  norm_cast

lemma cheaper {x y a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : b*x ≤ a*y) (h : x+y ≤ r) : x/a ≤ r/(a+b) := by
  rw [div_le_div_iff₀ ha (by positivity)]
  linarith only [hc,mul_le_mul_of_nonneg_left h ha.le]

def density {r : ℕ} (j : ℕ) (g : BitGraph r) := area2 g / j

lemma density_nonneg {r : ℕ} (j : ℕ) (g : BitGraph r) : 0 ≤ density j g :=
  div_nonneg (area_nonneg _) (by positivity)

theorem one_step {t H : ℝ} (hH : 0 ≤ H) (h : CrossBound H) (ht : 1 ≤ t)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let x := (alongRows (layout g hn) g).merged p
    let y := (alongCols (layout g hn) g).merged p
    (if takeRows a b x y then density a x else density b y) ≤
      (1+11/t)*density (a+b) g + H*(n:ℝ)^4*t^4 := by
  dsimp only
  have hu := area_sum g hn p hH h ht
  have ha' : 0 < (a:ℝ) := by positivity
  have hb' : 0 < (b:ℝ) := by positivity
  have hd : (1:ℝ) ≤ a+b := by exact_mod_cast (show 1 ≤ a+b by omega)
  apply le_trans (b:=((1+11/t)*area2 g+H*(n:ℝ)^4*t^4)/(a+b))
  · split
    next hc => exact cheaper ha' hb' ((row_test ..).mp hc) hu
    next hc =>
      rw [add_comm (a:ℝ)]
      exact cheaper hb' ha' (le_of_not_ge (mt (row_test ..).mpr hc))
        (by rwa [add_comm])
  · rw [density,Nat.cast_add,add_div,mul_div_assoc]
    exact add_le_add le_rfl (div_le_self (by positivity) hd)

#print axioms port_total
#print axioms area_sum
#print axioms one_step
end
end Rectangles.Grid.Binary
