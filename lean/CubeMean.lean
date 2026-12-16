import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/- Uniform means. No probability measure or independence framework is
   needed for the random-order bound. -/
namespace Rectangles.Grid.Cube
open Finset
noncomputable section

def mean {X : Type} [Fintype X] (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

variable {X Y : Type} [Fintype X] [Fintype Y]

lemma card_pos (X : Type) [Fintype X] [Nonempty X] : 0 < (Fintype.card X : ℝ) := by
  exact_mod_cast Fintype.card_pos

lemma mean_add (f g : X → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

lemma mean_mul (c : ℝ) (f : X → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

lemma mean_right (f : X → ℝ) (c : ℝ) :
    mean (fun x => f x * c) = mean f * c := by
  rw [mean,mean,← sum_mul,div_mul_eq_mul_div]

lemma mean_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

lemma mean_const [Nonempty X] (a : ℝ) : mean (fun _ : X => a) = a := by
  rw [mean,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (card_pos X).ne']

lemma mean_le [Nonempty X] {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : mean f ≤ a :=
  (mean_mono (g:=fun _ => a) h).trans_eq (mean_const a)

lemma mean_switch (f : X → Y → ℝ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean,div_eq_mul_inv,← sum_mul]
  rw [sum_comm,mul_right_comm]

lemma mean_eq (p : X ≃ Y) (f : Y → ℝ) : mean (fun x => f (p x)) = mean f := by
  rw [mean,mean,p.sum_comp,Fintype.card_congr p]

lemma mean_sum {Z : Type} (s : Finset Z) (f : X → Z → ℝ) :
    mean (fun x => ∑ z ∈ s, f x z) = ∑ z ∈ s, mean (fun x => f x z) := by
  simp only [mean,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

lemma mean_prod (f : X × Y → ℝ) :
    mean f = mean (fun x => mean (fun y => f (x,y))) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,← sum_mul]
  simp only [mul_inv_rev]
  ring

lemma mean_sq (f g : X → ℝ) :
    (mean (fun x => f x * g x))^2 ≤ mean (fun x => f x ^ 2) * mean (fun x => g x ^ 2) := by
  rw [mean,mean,mean,div_pow,div_mul_div_comm,sq (Fintype.card X : ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ f g) (by positivity)

theorem one_le_mean [Nonempty X] (f : X → ℝ) : ∃ x, f x ≤ mean f := by
  obtain ⟨x,_,hx⟩ := exists_min_image univ f univ_nonempty
  refine ⟨x,?_⟩
  have hh := mean_mono (f:=fun _ => f x) (g:=f) (fun i => hx i (mem_univ i))
  rwa [mean_const] at hh

def hit (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

lemma hit_pos (p : Prop) [Decidable p] : 0 ≤ hit p := by
  unfold hit
  split <;> norm_num

lemma hit_mean (p : X → Prop) [DecidablePred p] :
    mean (fun x => hit (p x)) = (↑(univ.filter p).card:ℝ) / Fintype.card X := by
  simp only [mean,hit,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

#print axioms mean_sq
#print axioms one_le_mean
end
end Rectangles.Grid.Cube
