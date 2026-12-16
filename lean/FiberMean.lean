import CubeMean
import Mathlib.Data.Fintype.Perm

/- Conditioning on prescribed values of some independent letters.
   The alphabet is arbitrary. We will apply the lemma to bits. -/
namespace Rectangles.Grid.Fibers
open Finset Cube
noncomputable section

variable {X : Type} [Fintype X]

lemma mean_sub (f g : X → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  rw [mean,mean,mean,sum_sub_distrib,sub_div]

lemma mean_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

lemma square_mean [Nonempty X] (f : X → ℝ) :
    mean f ^ 2 ≤ mean (fun x => f x ^ 2) := by
  have hh := mean_sq f (fun _ => 1)
  simp only [mul_one,one_pow,mean_const] at hh
  exact hh

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]

def mark (s : Finset I) (v x : I → A) := ∏ i ∈ s, hit (x i = v i)
def mass (A : Type) [Fintype A] (n : ℕ) := (1 / (Fintype.card A:ℝ))^n

lemma mass_pos (A : Type) [Fintype A] [Nonempty A] (n : ℕ) : 0 < mass A n :=
  pow_pos (one_div_pos.mpr (card_pos A)) _

omit [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] in
lemma mark_bounds (s : Finset I) (v x : I → A) :
    0 ≤ mark s v x ∧ mark s v x ≤ 1 := by
  constructor
  · exact prod_nonneg fun _ _ => hit_pos _
  · unfold mark
    apply prod_le_one₀ (fun _ _ => hit_pos _)
    intro i _
    unfold hit
    split <;> norm_num

theorem mark_mean (s : Finset I) (v : I → A) :
    mean (mark s v) = mass A s.card := by
  let f := fun (i : I) (a : A) => if i ∈ s then hit (a = v i) else 1
  have he (x : I → A) : (∏ i, f i (x i)) = mark s v x := by
    simp only [f,mark,prod_ite_mem,univ_inter]
  have hs (i : I) : (∑ a, f i a) = (Fintype.card A:ℝ) *
      (if i ∈ s then 1/(Fintype.card A:ℝ) else 1) := by
    by_cases h : i ∈ s
    · simp [f,h,hit,(card_pos A).ne']
    simp [f,h]
  have h := Fintype.prod_sum f
  simp only [he,hs,prod_mul_distrib,prod_const,prod_ite_mem,univ_inter,card_univ] at h
  rw [mean,← h,Fintype.card_fun,Nat.cast_pow,mul_div_cancel_left₀ _
    (pow_pos (card_pos A) _).ne']
  rfl

theorem mark_joint (s t : Finset I) (v w : I → A) (hs : Disjoint s t) :
    mean (fun x => mark s v x * mark t w x) = mass A s.card * mass A t.card := by
  let z := fun i => if i ∈ s then v i else w i
  have he : (fun x => mark s v x * mark t w x) = mark (s ∪ t) z := by
    funext x
    unfold mark
    rw [prod_union hs]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i hi => ?_)
    · simp [z,hi]
    · have h : i ∉ s := fun h => disjoint_left.mp hs h hi
      simp [z,h]
  rw [he,mark_mean,card_union_of_disjoint hs,mass,pow_add]
  rfl

def delta (s : Finset I) (v x : I → A) := mark s v x - mass A s.card

theorem perpendicular (s t : Finset I) (v w : I → A) (hs : Disjoint s t) :
    mean (fun x => delta s v x * delta t w x) = 0 := by
  simp only [delta,mul_sub,sub_mul]
  rw [mean_sub,mean_sub,mean_sub,mark_joint _ _ _ _ hs,mean_mul,mean_right,
    mean_const,mark_mean,mark_mean]
  ring

theorem length (s : Finset I) (v : I → A) :
    mean (fun x => delta s v x * delta s v x) ≤ mass A s.card := by
  have h : mean (fun x => mark s v x * mark s v x) ≤ mass A s.card := by
    rw [← mark_mean s v]
    exact mean_mono fun x => mul_le_of_le_one_right (mark_bounds s v x).1 (mark_bounds s v x).2
  simp only [delta,mul_sub,sub_mul]
  rw [mean_sub,mean_sub,mean_sub,mean_mul,mean_right,mean_const,mark_mean]
  nlinarith only [h,sq_nonneg (mass A s.card)]

def given (f : (I → A) → ℝ) (s : Finset I) (v : I → A) :=
  mean (fun x => f x * mark s v x) / mass A s.card

lemma centered (f : (I → A) → ℝ) (s : Finset I) (v : I → A) :
    mean (fun x => f x * delta s v x) = (given f s v - mean f) * mass A s.card := by
  simp only [delta,mul_sub]
  rw [mean_sub,mean_right,given,sub_mul,div_mul_cancel₀ _ (mass_pos A _).ne']

#print axioms mark_joint
#print axioms perpendicular
#print axioms centered
end
end Rectangles.Grid.Fibers
