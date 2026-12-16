import BinaryLoss
import BinaryCauchy

namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

def indexLength (a b : ℕ) (r : Bool) (i : Page (level a) (level b)) :=
  rankLog (2 * level a) (upper r i)

def CrossBound (H : ℝ) : Prop :=
  ∀ (t : ℝ), 1 ≤ t → ∀ (a b : ℕ) (i : Page (level a) (level b)),
    (indexLength a b true i:ℝ)^2 + (indexLength a b false i:ℝ)^2 ≤
      2 * ((1+11/t)*((a:ℝ)^2+(b:ℝ)^2) + H*t^4)

lemma upper_sum {h k : ℕ} (i : Page h k) :
    (upper true i:ℝ) + upper false i = 2*((h:ℝ)+k) := by
  have hh : i.val ≤ span h k := Nat.le_of_lt_succ i.isLt
  have : upper true i + upper false i = 2*(h+k) := Nat.sub_add_cancel hh
  exact_mod_cast this

lemma compose_loss {x y t L F : ℝ} (ht : 1 ≤ t) (hx : 0 ≤ x)
    (hl : 0 ≤ L) (hf : 0 ≤ F) (hy : y ≤ (1+3/t)*x+2*L*t^3) :
    (1+2/t)*y + F*t^3 ≤ (1+11/t)*x+(6*L+F)*t^4 := by
  have ht' : 0 < t := by linarith
  have hc : (1+2/t)*(1+3/t) ≤ 1+11/t := by field_simp; linarith
  have hd : 1+2/t ≤ 3 := by field_simp; linarith
  have hm := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 1+2/t)
  calc
    _ ≤ (1+11/t)*x+(6*L+F)*t^3 := by
      linarith only [hm,mul_le_mul_of_nonneg_right hc hx,
        mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ L*t^3)]
    _ ≤ _ := by gcongr; norm_num

theorem crossing_estimate {A C : ℝ} (hr : PartitionLaw A C) :
    ∃ H, 0 ≤ H ∧ CrossBound H := by
  obtain ⟨D,hd,hl⟩ := loss_bound hr
  have hD : 0 ≤ lossCoeff D := by unfold lossCoeff; positivity
  have ha := hr.factor
  refine ⟨6*(2*lossCoeff D+A)+lossCoeff D, by positivity, ?_⟩
  intro t ht a b i
  have hw (r : Bool) := rank_sq hr ht hd hl (2 * level a) (upper r i)
  have he : A*level a + A*level b ≤ (1+3/t)*((a:ℝ)^2+(b:ℝ)^2) +
      2*(2*lossCoeff D+A)*t^3 := by
    linarith only [level_sq hr ht hd hl a,level_sq hr ht hd hl b]
  have hu := compose_loss ht (by positivity) (by positivity) hD he
  have hv := add_le_add (hw true) (hw false)
  unfold indexLength
  refine hv.trans ?_
  have h := congrArg (fun z => (1+2/t)*A*z) (upper_sum i)
  linarith only [h,hu]

lemma single_fan {J : ℕ} (h : J ≤ 1) (f : Fin J → ℕ) (i : Fin J) :
    ∑ j, f j = f i := by
  rw [sum_eq_single_of_mem i (mem_univ i)]
  intro j _ hj
  exact False.elim (hj (Fin.ext (by omega)))

variable {n R S : ℕ} (g : BitGraph n) (hn : n=R*S)
    (p : ((layout g hn).spread g).d.Pages)

theorem port_estimate {t H : ℝ} (hH : 0 ≤ H) (h : CrossBound H)
    (ht : 1 ≤ t) (a : Pair R) (b : Pair S) :
    (first (layout g hn) g p a b:ℝ)^2 + (second (layout g hn) g p b a:ℝ)^2 ≤
      2*((1+11/t)*((diagonal (layout g hn) g a b true:ℝ)^2 +
        (diagonal (layout g hn) g a b false:ℝ)^2) + H*t^4) := by
  let u := layout g hn
  let J := (a.val,b.val)
  have hp := one_piece g hn J
  have ht' : 0 < t := by linarith
  by_cases hh : 0 < (u.slices g).pieces J
  · let i : Fin ((u.slices g).pieces J) := ⟨0,hh⟩
    rw [first,second,fan,fan,single_fan hp _ i,single_fan hp _ i]
    have he (r : Bool) : (u.slices g).width ⟨J,i⟩ r = diagonal u g a b r :=
      (whole g hn J r i).trans (diagonal_eq u g a b r)
    rw [← he true,← he false]
    exact h t ht _ _ (p ⟨J,i⟩)
  · have hf {r k} (l : Lane u g r k) : fan l p J = 0 := by
      refine sum_eq_zero fun j _ => ?_
      exact (hh (lt_of_le_of_lt (Nat.zero_le _) j.isLt)).elim
    rw [first,second,hf,hf,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    positivity

#print axioms crossing_estimate
#print axioms port_estimate
end
end Rectangles.Grid.Binary
