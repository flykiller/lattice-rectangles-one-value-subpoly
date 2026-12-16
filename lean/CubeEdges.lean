import MergeTree
import CubeMean
import Mathlib.Data.Fintype.Perm

namespace Rectangles.Grid.Cube
open Finset
noncomputable section
abbrev Point (m : ℕ) := Fin m → Bool
abbrev Inc (I : Type) := I × (I → Bool)

section
variable {I : Type} [DecidableEq I]
def flipBit (i : I) : Equiv.Perm (I → Bool) where
  toFun x j := if j=i then !(x j) else x j
  invFun x j := if j=i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j=i <;> simp [h]
  right_inv x := by funext j; by_cases h : j=i <;> simp [h]

end

structure Drawing {n : ℕ} (g : BitGraph n) (m : ℕ) where
  pos : Fin n ≃ Point m
  axis : g.E → Fin m
  diff : ∀ e i, pos (g.src e) i ≠ pos (g.dst e) i ↔ i = axis e

end
end Rectangles.Grid.Cube

namespace Rectangles.Grid.Cube.Drawing
open Finset
open scoped Classical
noncomputable section

variable {n m : ℕ} {g : BitGraph n} (d : Drawing g m)

lemma divide_sum {A : Type} [Fintype A] (f : A → ℝ) (b : ℝ) :
    (∑ a, f a) / b = ∑ a, f a / b := by simp only [div_eq_mul_inv,sum_mul]

def mass (z : Inc (Fin m)) : ℝ :=
  (Fintype.card (Point m):ℝ) * (∑ e, if d.axis e = z.1 then
    (hit (z.2 = d.pos (g.src e)) + hit (z.2 = d.pos (g.dst e))) / 2 else 0)

lemma test (i : Fin m) (w : Point m → ℝ) :
    mean (fun y => d.mass (i,y) * w y) =
      ∑ e, if d.axis e = i then (w (d.pos (g.src e)) + w (d.pos (g.dst e))) / 2
      else 0 := by
  simp only [mean,mass,mul_assoc,← mul_sum]
  rw [mul_div_cancel_left₀ _ (card_pos (Point m)).ne']
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : d.axis e = i
  · simp only [ite_eq_left h,hit,div_mul_eq_mul_div,add_mul,← divide_sum,
      sum_add_distrib,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq']
  · simp [h]

theorem mean_axis (i : Fin m) :
    mean (fun y => d.mass (i,y)) = (Fintype.card {e // d.axis e = i}:ℝ) := by
  have hh := d.test i (fun _ => 1)
  simp only [mul_one] at hh
  rw [hh,Fintype.card_subtype,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  split <;> norm_num
#print axioms mean_axis
end
end Rectangles.Grid.Cube.Drawing
