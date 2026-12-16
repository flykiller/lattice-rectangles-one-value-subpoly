import FastTiles

namespace Rectangles.Fast
open Finset

structure Six where
  y : ℤ
  iy : ℤ
  yy : ℤ
  iiy : ℤ
  iyy : ℤ
  yyy : ℤ
  deriving Repr, DecidableEq

def zero : Six := ⟨0,0,0,0,0,0⟩

def totals (n : ℕ) (f : ℕ → ℤ) : Six :=
  ⟨∑ i ∈ range n, f i, ∑ i ∈ range n, (i:ℤ)*f i,
   ∑ i ∈ range n, f i^2, ∑ i ∈ range n, (i:ℤ)^2*f i,
   ∑ i ∈ range n, (i:ℤ)*f i^2, ∑ i ∈ range n, f i^3⟩

theorem totals_same {n : ℕ} {f g : ℕ → ℤ} (he : ∀ i < n, f i = g i) :
    totals n f = totals n g := by
  simp only [totals,Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply sum_congr rfl <;>
    intro i hi <;> rw [he i (mem_range.mp hi)]

theorem totals_empty (f : ℕ → ℤ) : totals 0 f = zero := by simp [totals,zero]

def addLine (n : ℕ) (t v : ℤ) (p : Six) : Six :=
  let i := s1 n
  let ii := s2 n
  let iii := s3 n
  ⟨p.y+t*i+v*n,
   p.iy+t*ii+v*i,
   p.yy+2*(t*p.iy+v*p.y)+t^2*ii+2*t*v*i+v^2*n,
   p.iiy+t*iii+v*ii,
   p.iyy+2*(t*p.iiy+v*p.iy)+t^2*iii+2*t*v*ii+v^2*i,
   p.yyy+3*(t*p.iyy+v*p.yy)+3*(t^2*p.iiy+2*t*v*p.iy+v^2*p.y)+
     t^3*iii+3*t^2*v*ii+3*t*v^2*i+v^3*n⟩

theorem addLine_ok (n : ℕ) (t v : ℤ) (f : ℕ → ℤ) :
    addLine n t v (totals n f) = totals n (fun i => f i + t*i+v) := by
  induction n with
  | zero => simp [totals,addLine,s1,s2,s3]
  | succ n ih =>
    simp only [totals,addLine,Six.mk.injEq] at ih
    simp only [totals,addLine,Six.mk.injEq,sum_range_succ,s1_add,s2_add,s3_add,
      Nat.cast_succ,← ih.1,← ih.2.1,← ih.2.2.1,← ih.2.2.2.1,← ih.2.2.2.2.1,
      ← ih.2.2.2.2.2]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

def turn (n h : ℕ) (p : Six) : Six :=
  ⟨(n:ℤ)*h-p.y,
   s1 n*h-(p.yy-p.y)/2,
   (n:ℤ)*(h:ℤ)^2-2*p.iy-p.y,
   s2 n*h-(2*p.yyy-3*p.yy+p.y)/6,
   s1 n*(h:ℤ)^2-(2*p.iyy+p.yy-2*p.iy-p.y)/2,
   (n:ℤ)*(h:ℤ)^3-3*p.iiy-3*p.iy-p.y⟩

#print axioms addLine_ok
end Rectangles.Fast
