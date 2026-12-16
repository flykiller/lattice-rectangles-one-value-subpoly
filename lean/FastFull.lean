import FastFour
import FastStack

namespace Rectangles.Fast
open Finset

def body (z : Six) : Four :=
  ⟨4*z.y, 2*(z.yy+z.y)+4*(z.iy+z.y),
   4*((2*z.yyy+3*z.yy+z.y)/6+z.iiy+2*z.iy+z.y),
   2*(z.iyy+z.yy+z.iy+z.y)⟩

def Six.push (z : Six) (i : ℕ) (u : ℤ) : Six :=
  ⟨z.y+u,z.iy+i*u,z.yy+u^2,z.iiy+(i:ℤ)^2*u,z.iyy+i*u^2,z.yyy+u^3⟩

theorem totals_add (n : ℕ) (f : ℕ → ℤ) :
    totals (n+1) f = (totals n f).push n (f n) := by
  simp only [totals,sum_range_succ,Six.push]

theorem square_add (z : Six) (u : ℕ) :
    (2*(z.yyy+(u:ℤ)^3)+3*(z.yy+(u:ℤ)^2)+(z.y+u))/6 =
      (2*z.yyy+3*z.yy+z.y)/6+p2 u := by
  rw [← Int.add_mul_ediv_left _ _ (by decide : (6:ℤ) ≠ 0),p2_eq]
  congr 1
  ring

theorem eval_body_add (w : Four) (z : Six) (i u : ℕ) :
    w.eval (body (z.push i u)) = w.eval (body z) + 4*w.eval (row u (i+1)) := by
  simp only [Four.eval,body,Six.push,row,Nat.cast_succ,square_add]
  have h := p1_eq u
  linarith only [congrArg (fun x : ℤ => w.l*x) h,
    congrArg (fun x : ℤ => w.t*x*((i:ℤ)+1)) h]

theorem eval_body (w : Four) (n : ℕ) (y : ℕ → ℕ) :
    w.eval (body (totals n (fun i => (y (i+1):ℤ)))) =
      ∑ k ∈ pos n, 4*w.eval (row (y k) k) := by
  induction n with
  | zero => simp [Four.eval,body,totals]
  | succ n ih =>
    rw [sum_pos_add,totals_add,eval_body_add,ih]

#print axioms eval_body
end Rectangles.Fast
