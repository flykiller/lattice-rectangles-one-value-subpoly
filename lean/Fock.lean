import FieldImports
import Mathlib.Data.Nat.Factorial.Basic

/- A bag stores multiplicities, with one extra occurrence added or
   removed at a time. All calculations have finite support. -/
namespace Rectangles.Grid
open Finset
noncomputable section

abbrev Bag (I : Type) := I → ℕ
variable {I : Type} [DecidableEq I]

def up (b : Bag I) (i : I) : Bag I := fun j => b j + if i=j then 1 else 0
def down (b : Bag I) (i : I) : Bag I := fun j => b j - if i=j then 1 else 0

@[simp] theorem up_same (b : Bag I) (i : I) : up b i i = b i + 1 := by simp [up]
@[simp] theorem down_same (b : Bag I) (i : I) : down b i i = b i - 1 := by simp [down]

theorem up_away (b : Bag I) {i j : I} (h : i ≠ j) : up b i j = b j := by simp [up,h]
theorem down_away (b : Bag I) {i j : I} (h : i ≠ j) : down b i j = b j := by simp [down,h]

@[simp] theorem down_up (b : Bag I) (i : I) : down (up b i) i = b := by
  funext j
  simp [down,up]

theorem up_down (b : Bag I) (i : I) (h : 0 < b i) : up (down b i) i = b := by
  funext j
  by_cases hh : i = j
  · subst j; simp only [up_same,down_same]; omega
  · simp [up,down,hh]

theorem down_swap (b : Bag I) (i j : I) : down (down b i) j = down (down b j) i := by
  funext k
  simp only [down]
  omega

theorem down_up_swap (b : Bag I) {i j : I} (h : i ≠ j) :
    down (up b i) j = up (down b j) i := by
  funext k
  by_cases g : i=k
  · subst k; simp [down,up,(Ne.symm h)]
  · simp [down,up,g]

variable [Fintype I]

def mass (e : I → ℕ) (b : Bag I) : ℕ := ∑ i, e i * b i
def fac (b : Bag I) : ℚ := ∏ i, ((b i).factorial : ℚ)

omit [DecidableEq I] in
theorem fac_pos (b : Bag I) : 0 < fac b := by
  exact prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (b i)

@[simp] theorem mass_up (e : I → ℕ) (b : Bag I) (i : I) :
    mass e (up b i) = mass e b + e i := by
  simp [mass,up,mul_add,sum_add_distrib,mul_ite]

theorem mass_down (e : I → ℕ) (b : Bag I) (i : I) (h : 0 < b i) :
    mass e b = mass e (down b i) + e i := by
  rw [← mass_up,up_down _ _ h]

@[simp] theorem fac_up (b : Bag I) (i : I) : fac (up b i) = (b i+1:ℚ)*fac b := by
  have hh (j : I) : ((up b i j).factorial : ℚ) =
      (if i=j then (b i+1:ℚ) else 1) * (b j).factorial := by
    by_cases h : i=j
    · subst j; simp [Nat.factorial_succ]
    · simp [up_away b h,h]
  simp only [fac,hh,prod_mul_distrib]
  simp

variable {R : Type} [CommRing R]

abbrev Table (I R : Type) := Bag I → Bag I → R

def hit (i : I) (f : Bag I → R) (t : Bag I) := (t i:R)*f (down t i)

omit [Fintype I] in
lemma hit_swap (i j : I) (f : Bag I → R) (t : Bag I) :
    hit i (hit j f) t = hit j (hit i f) t := by
  by_cases h : i=j
  · subst j; rfl
  · rw [hit,hit,hit,hit,down_swap,down_away t h,down_away t (Ne.symm h),mul_left_comm]

omit [Fintype I] in
lemma hit_up (i j : I) (f : Bag I → R) (t : Bag I) :
    hit i f (up t j) =
    hit i (fun s => f (up s j)) t + (if i=j then f t else 0) := by
  by_cases h : i=j
  · subst j
    by_cases ht : 0 < t i
    · simp [hit,up_down t i ht,add_mul]
    · simp [hit,show t i = 0 by omega]
  · simp [hit,h,up_away t (Ne.symm h),down_up_swap t (Ne.symm h)]

def act (c b : I → R) (f : Table I R) (t s : Bag I) : R :=
  (∑ i, c i * hit i (fun w => f w s) t) + ∑ j, b j * hit j (f t) s

theorem act_add (c b : I → R) (f g : Table I R) :
    act c b (f+g) = act c b f + act c b g := by
  funext t s
  simp only [act,hit,Pi.add_apply,mul_add,sum_add_distrib]
  ring

theorem act_scale (c b : I → R) (r : R) (f : Table I R) :
    act c b (r • f) = r • act c b f := by
  funext t s
  simp only [act,hit,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

def op (c b : I → R) : Table I R →ₗ[R] Table I R where
  toFun := act c b
  map_add' := act_add c b
  map_smul' := act_scale c b

@[simp] theorem op_apply (c b : I → R) (f : Table I R) : op c b f = act c b f := rfl

theorem hit_act (c b : I → R) (j : I) (f : Table I R) (t s : Bag I) :
    hit j (fun w => act c b f w s) t =
    act c b (fun x y => hit j (fun w => f w y) x) t s := by
  simp only [hit,act,mul_add,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    have hh := hit_swap j i (fun w => f w s) t
    unfold hit at hh
    rw [mul_left_comm,hh]
  · apply sum_congr rfl
    intro i _
    ring

theorem act_transpose (c b : I → R) (f : Table I R) (t s : Bag I) :
    act c b f t s = act b c (fun x y => f y x) s t := by
  unfold act; rw [add_comm]

theorem act_eq (c b : I → R) (f : Table I R) :
    act c b f =
    (∑ i, c i • (fun x y => hit i (fun w => f w y) x : Table I R)) +
    ∑ i, b i • (fun x y => hit i (f x) y : Table I R) := by
  funext t s
  simp only [act,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem act_comm (c b e d : I → R) (f : Table I R) :
    act c b (act e d f) = act e d (act c b f) := by
  have right (j : I) (t s : Bag I) : hit j (act e d f t) s =
      act e d (fun x y => hit j (f x) y) t s := by
    unfold hit
    rw [act_transpose e d f,act_transpose e d]
    exact hit_act d e j (fun x y => f y x) s t
  change _ = op e d (act c b f)
  rw [act_eq c b f,map_add,map_sum,map_sum]
  simp only [map_smul]
  funext t s
  rw [act]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,op_apply,smul_eq_mul,
    hit_act,right]

theorem act_up (c b : I → R) (j : I) (f : Table I R) (t s : Bag I) :
    act c b f (up t j) s =
    c j*f t s + act c b (fun x => f (up x j)) t s := by
  rw [act,act]
  simp only [hit_up,mul_add,sum_add_distrib,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true]
  ring

#print axioms act_comm
end
end Rectangles.Grid
