import FastBounds

namespace Rectangles.Fast
open Finset

structure Three where
  c : ℤ
  s : ℤ
  t : ℤ
  deriving Repr, DecidableEq

def Three.empty : Three := ⟨0,0,0⟩
def Three.plus (a b : Three) : Three := ⟨a.c+b.c,a.s+b.s,a.t+b.t⟩
def Three.dot (a b : Three) : ℤ := a.c*b.c+a.s*b.s+a.t*b.t

theorem Three.dot_plus (w a b : Three) :
    w.dot (a.plus b) = w.dot a + w.dot b := by simp only [dot,plus]; ring

theorem Three.dot_comm (a b : Three) : a.dot b = b.dot a := by
  unfold dot
  ring

def collect (f : ℕ → Three) : ℕ → Three → Three
  | 0, acc => acc
  | n+1, acc => collect f n (acc.plus (f (n+1)))

def fold (n : ℕ) (f : ℕ → Three) := collect f n Three.empty

theorem dot_collect (w : Three) (f : ℕ → Three) (n : ℕ) (acc : Three) :
    w.dot (collect f n acc) = w.dot acc + ∑ i ∈ pos n, w.dot (f i) := by
  induction n generalizing acc with
  | zero => simp [collect]
  | succ n ih => rw [collect,ih,Three.dot_plus,sum_pos_add]; ring

theorem dot_fold (w : Three) (n : ℕ) (f : ℕ → Three) :
    w.dot (fold n f) = ∑ i ∈ pos n, w.dot (f i) := by
  rw [fold,dot_collect]
  simp [Three.empty,Three.dot]

def measure (x y : ℕ) : Three := ⟨1,(x:ℤ)+y,(x:ℤ)*y⟩

def expand (w : Three) (p q : ℕ) : Four :=
  ⟨w.c,w.s*((p:ℤ)+q),w.t*p*q,w.t*((p:ℤ)^2+(q:ℤ)^2)⟩

def piece (p q : ℕ) (r : Four) : Three :=
  let v := ord q p
  ⟨v*r.c,v*((p:ℤ)+q)*r.l,v*((p:ℤ)*q*r.s+((p:ℤ)^2+(q:ℤ)^2)*r.t)⟩

theorem eval_piece (w : Three) (p q : ℕ) (r : Four) :
    w.dot (piece p q r) = ord q p * (expand w p q).eval r := by
  simp only [piece,Three.dot,expand,Four.eval]
  ring

theorem eval_point (w : Three) (p q g k : ℕ) :
    (expand w p q).eval (point g k) = w.dot (measure (X p q g k) (Y p q g k)) := by
  simp only [expand,Four.eval,point,Three.dot,measure,X,Y,Nat.cast_add,Nat.cast_mul]
  ring

def raw (m : ℕ) : Three :=
  fold (Nat.sqrt m) fun p => fold (cap m p) fun q => piece p q (slab m p q)

def value (w : Three) (p q g k : ℕ) : ℤ :=
  w.dot (measure (X p q g k) (Y p q g k))

def sorted (w : Three) (p q g k : ℕ) : ℤ :=
  ord q p * (ord k g * ord p g * value w p q g k)

theorem dot_raw (w : Three) (m : ℕ) :
    w.dot (raw m) =
      ∑ p ∈ pos (Nat.sqrt m), ∑ q ∈ pos (cap m p),
        ∑ k ∈ pos (stop m p q), ∑ g ∈ pos (upper m p q k), sorted w p q g k := by
  rw [raw,dot_fold]
  refine sum_congr rfl fun p hp => ?_
  rw [dot_fold]
  refine sum_congr rfl fun q hq => ?_
  rw [eval_piece,eval_slab _ m (mem_pos.mp hp).1 (mem_pos.mp hq).1]
  simp only [mul_sum,eval_point,sorted,value]

#print axioms dot_raw
end Rectangles.Fast
