import Fock
import Pluck

/- Matrix elements with labelled input and output occurrences. This is
   D(target,source) multiplied by the product of target factorials. -/
namespace Rectangles.Grid
open Finset
noncomputable section

variable {I P : Type} [DecidableEq I] [Fintype I]

def vacuum (t s : Bag I) : ℚ := if t=s then fac t else 0

lemma vacuum_up (t s : Bag I) (j : I) :
    vacuum (up t j) s = (s j:ℚ)*vacuum t (down s j) := by
  by_cases he : up t j = s
  · subst s; simp [vacuum]
  rw [vacuum,ite_eq_right he,vacuum]
  split
  next h =>
    have hz : s j = 0 := by
      by_contra! hne
      apply he
      rw [h,up_down _ _ (by omega)]
    simp [hz]
  next => rw [mul_zero]

theorem act_right (c b : I → ℚ) (j : I) (f : Table I ℚ) (t s : Bag I) :
    hit j (act c b f t) s = act c b (fun x y => hit j (f x) y) t s := by
  unfold hit
  rw [act_transpose c b f,act_transpose c b]
  exact hit_act b c j (fun x y => f y x) s t

variable (C B : P → I → ℚ)

def matrix : List P → Table I ℚ
  | [] => vacuum
  | i::p => op (C i) (B i) (matrix p)

theorem matrix_up (p : List P) (j : I) :
    (fun t s => matrix C B p (up t j) s) =
      (fun t s => hit j (matrix C B p t) s) +
      pluck p (fun i r => C i j • matrix C B r) := by
  induction p with
  | nil =>
    funext t s
    simp only [matrix,pluck,add_zero,hit,vacuum_up]
  | cons i p ih =>
    have hh : (fun t s => matrix C B (i::p) (up t j) s) =
        C i j • matrix C B p +
        op (C i) (B i) (fun t s => matrix C B p (up t j) s) := by
      funext t s
      simp only [matrix,op_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,act_up]
    rw [hh,ih,map_add,pluck]
    have hm := pluck_map (op (C i) (B i)).toAddMonoidHom p (fun q r => C q j • matrix C B r)
    simp only [LinearMap.toAddMonoidHom_coe,map_smul] at hm
    rw [hm]
    funext t s
    simp only [matrix,op_apply,Pi.add_apply,act_right]
    ring

theorem matrix_support (p : List P) (t s : Bag I) (hn : matrix C B p t s ≠ 0) :
    ∀ j, t j ≤ s j+p.length := by
  induction p generalizing t s with
  | nil =>
    by_cases he : t=s
    · subst t; simp
    · simp [matrix,vacuum,he] at hn
  | cons i p ih =>
    rw [matrix,op_apply,act] at hn
    by_cases hs : (∑ j, C i j * hit j (fun w => matrix C B p w s) t) = 0
    · rw [hs,zero_add] at hn
      obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hn
      have hh := ih t (down s j) (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hj).2).2
      intro k
      specialize hh k
      simp only [down,List.length_cons] at hh ⊢
      by_cases h : j=k <;> simp only [h,↓reduceIte] at hh <;> omega
    · obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hs
      have hh := ih (down t j) s (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hj).2).2
      intro k
      specialize hh k
      simp only [down,List.length_cons] at hh ⊢
      by_cases h : j=k <;> simp only [h,↓reduceIte] at hh <;> omega

#print axioms matrix_up
#print axioms matrix_support
end
end Rectangles.Grid
