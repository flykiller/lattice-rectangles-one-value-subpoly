import FastInterval

/- The same four statistics suffice for any cost c + l(g+k) +
   s(g²+k²) + t gk. Keep the coefficients arbitrary throughout. -/
namespace Rectangles.Fast
open Finset

structure Four where
  c : ℤ
  l : ℤ
  s : ℤ
  t : ℤ
  deriving Repr, DecidableEq

def Four.eval (w r : Four) : ℤ := w.c*r.c+w.l*r.l+w.s*r.s+w.t*r.t

def Four.minus (r u : Four) : Four := ⟨r.c-u.c,r.l-u.l,r.s-u.s,r.t-u.t⟩

theorem Four.eval_minus (w r u : Four) :
    w.eval (r.minus u) = w.eval r - w.eval u := by unfold eval minus; ring

def point (g k : ℕ) : Four := ⟨1,(g:ℤ)+k,(g:ℤ)^2+(k:ℤ)^2,(g:ℤ)*k⟩

def row (u k : ℕ) : Four :=
  ⟨u,p1 u+(u:ℤ)*k,p2 u+u*(k:ℤ)^2,p1 u*k⟩

theorem eval_row (w : Four) (u k : ℕ) :
    w.eval (row u k) = ∑ g ∈ pos u, w.eval (point g k) := by
  induction u with
  | zero => simp [Four.eval,row,p1,p2,s1,s2]
  | succ u ih =>
    rw [sum_pos_add,← ih]
    simp only [Four.eval,row,point,p1_add,p2_add,Nat.cast_succ]
    ring

def edge (z k : ℕ) : Four :=
  ⟨4*(z:ℤ)-2,2*(z:ℤ)^2+(4*(z:ℤ)-2)*k,
   4*p2 z-2*(z:ℤ)^2+(4*(z:ℤ)-2)*(k:ℤ)^2,2*(z:ℤ)^2*k⟩

theorem eval_edge (w : Four) (z k : ℕ) :
    w.eval (edge z k) = 4*w.eval (row z k)-2*w.eval (point z k) := by
  have he : 4*p1 z-2*(z:ℤ) = 2*(z:ℤ)^2 := by linarith only [p1_eq z]
  simp only [Four.eval,row,point,edge]
  rw [← he]
  linarith only [congrArg (fun x : ℤ => w.s*x) he]

def low (p a : ℕ) : Four :=
  ⟨(4*(p:ℤ)-2)*a,2*(p:ℤ)^2*a+(4*(p:ℤ)-2)*p1 a,
   (4*p2 p-2*(p:ℤ)^2)*a+(4*(p:ℤ)-2)*p2 a,2*(p:ℤ)^2*p1 a⟩

def high (h : ℕ) : Four :=
  ⟨4*p1 h-2*(h:ℤ),6*p2 h-2*p1 h,4*(h:ℤ)*p2 h,2*p3 h⟩

theorem eval_low (w : Four) (p a : ℕ) :
    w.eval (low p a) = ∑ k ∈ pos a, w.eval (edge p k) := by
  induction a with
  | zero => simp [Four.eval,low,p1,p2,s1,s2]
  | succ a ih =>
    rw [sum_pos_add,← ih]
    simp only [Four.eval,low,edge,p1_add,p2_add,Nat.cast_succ]
    ring

theorem eval_high (w : Four) (h : ℕ) :
    w.eval (high h) = ∑ k ∈ pos h, w.eval (edge k k) := by
  induction h with
  | zero => simp [Four.eval,high,p1,p2,p3,s1,s2,s3]
  | succ h ih =>
    rw [sum_pos_add,← ih]
    simp only [Four.eval,high,edge,p1_add,p2_add,p3_add,Nat.cast_succ]
    ring

#print axioms eval_high
#print axioms eval_low
end Rectangles.Fast
