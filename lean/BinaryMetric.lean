import CubeEdges
import Mathlib.Algebra.BigOperators.Fin

/- The geometric input to conversion. Summing over ordered pairs
   counts each unordered edge twice on both sides. -/
namespace Rectangles.Grid.Binary
open Finset Cube
noncomputable section

def front {m : ℕ} (b : Bool) (x : Point m) : Point (m+1) :=
  Fin.cases b (fun j => x j)

def twoFaces (m : ℕ) : Bool × Point m ≃ Point (m+1) where
  toFun p := front p.1 p.2
  invFun x := (x 0,fun j => x j.succ)
  left_inv p := by simp [front]
  right_inv x := by
    funext j
    cases j using Fin.cases <;> simp [front]

variable {m : ℕ}

lemma flip_zero (b : Bool) (x : Point m) :
    flipBit 0 (front b x) = front (!b) x := by
  funext j
  cases j using Fin.cases <;> simp [flipBit,front]

lemma flip_succ (b : Bool) (x : Point m) (i : Fin m) :
    flipBit i.succ (front b x) = front b (flipBit i x) := by
  funext j
  cases j using Fin.cases <;> simp [flipBit,front,(Fin.succ_ne_zero i).symm]

lemma sum_front (f : Point (m+1) → ℝ) :
    ∑ y, f y = ∑ x : Point m, (f (front false x)+f (front true x)) := by
  rw [← (twoFaces m).sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
  exact add_comm _ _

def completeMass (f : Point m → Point m → ℝ) := ∑ x, ∑ y, f x y
def cubeMass (f : Point m → Point m → ℝ) := ∑ x, ∑ i, f x (flipBit i x)
def face (f : Point (m+1) → Point (m+1) → ℝ) (b : Bool) :=
  fun x y : Point m => f (front b x) (front b y)
def joining (f : Point (m+1) → Point (m+1) → ℝ) :=
  ∑ x : Point m, (f (front false x) (front true x) + f (front true x) (front false x))

lemma cube_split (f : Point (m+1) → Point (m+1) → ℝ) :
    cubeMass f = cubeMass (face f false) + cubeMass (face f true) + joining f := by
  rw [cubeMass,sum_front]
  simp only [cubeMass,face,joining,Fin.sum_univ_succ,flip_zero,flip_succ,
    Bool.not_true,Bool.not_false,sum_add_distrib]
  ring

def Four (f : Point m → Point m → ℝ) : Prop :=
  ∀ a b c d, f a d + f b c ≤ f a c + f b d + f a b + f d c

lemma complete_split (f : Point (m+1) → Point (m+1) → ℝ) (h : Four f) :
    completeMass f ≤ 2*(completeMass (face f false)+completeMass (face f true)) +
      (2:ℝ)^m * joining f := by
  rw [completeMass,sum_front]
  calc
    _ ≤ ∑ x : Point m, ∑ y : Point m,
         (2*(face f false x y + face f true x y) +
          f (front false x) (front true x) + f (front true y) (front false y)) := by
      apply sum_le_sum
      intro x _
      rw [sum_front,sum_front,← sum_add_distrib]
      apply sum_le_sum
      intro y _
      unfold face
      linarith only [h (front false x) (front true x) (front false y) (front true y)]
    _ = _ := by
      simp only [completeMass,joining,sum_add_distrib,← mul_sum,sum_const,card_univ,
        nsmul_eq_mul,Point,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
        Nat.cast_ofNat]
      ring

theorem cube_metric (f : Point m → Point m → ℝ) (hd : ∀ x, f x x = 0)
    (h : Four f) : 2*completeMass f ≤ (2:ℝ)^m*cubeMass f := by
  induction m with
  | zero =>
    have hz (x y : Point 0) : f x y = 0 := (congrArg (f x) (Subsingleton.elim y x)).trans (hd x)
    simp [completeMass,cubeMass,hz]
  | succ m ih =>
    have hb (b) := ih (face f b) (fun x => hd _) (fun _ _ _ _ => h _ _ _ _)
    rw [cube_split,pow_succ]
    linarith only [complete_split f h,hb true,hb false]

#print axioms complete_split
#print axioms cube_metric
end
end Rectangles.Grid.Binary
