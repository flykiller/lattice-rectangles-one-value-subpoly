import FastScale
import FastMobius

namespace Rectangles.Fast
open Finset ArithmeticFunction

def primitive (w : Three) (N : ℕ) :=
  ∑ p ∈ pos N, ∑ q ∈ pos N, if p.gcd q = 1 then shape w N p q else 0

def factor (w : Three) (e : ℕ) (u : ℤ) : Three :=
  let v := scale w e
  ⟨u*v.c,u*v.s,u*v.t⟩

theorem dot_factor (w : Three) (e : ℕ) (u : ℤ) (z : Three) :
    (factor w e u).dot z = u*(scale w e).dot z := by
  simp only [factor,Three.dot]
  ring

def term (w : Three) (N e : ℕ) (u : ℤ) :=
  (factor w e u).dot (raw (N/e))

theorem primitive_eq (w : Three) (N : ℕ) :
    ∑ e ∈ pos (N/2), term w N e (moebius e) = primitive w N := by
  have ht (e : ℕ) (_he : e ∈ pos N) (hte : N/2 < e) :
      term w N e (moebius e) = 0 := by
    have hl : N/e < 2 := by
      by_contra! h
      rw [Nat.le_div_iff_mul_le (by omega : 0 < e)] at h
      omega
    exact raw_small _ hl
  rw [sum_pos_enlarge (Nat.div_le_self N 2) _ ht,primitive,← invert N (shape w N)]
  refine sum_congr rfl fun e he => ?_
  rw [term,dot_factor,scale_raw w N (mem_pos.mp he).1]

def placement (n : ℕ) : Three := ⟨(n:ℤ)^2,-(n:ℤ),1⟩

theorem placement_eq {n : ℕ} (hn : 0 < n) (p q g k : ℕ) :
    test (placement n) (n-1) p q g k =
      (((n-X p q g k)*(n-Y p q g k):ℕ):ℤ) := by
  rw [test]
  split
  · next h =>
    rw [side,max_le_iff] at h
    rw [Nat.cast_mul,Nat.cast_sub (show X p q g k ≤ n by omega),
        Nat.cast_sub (show Y p q g k ≤ n by omega)]
    simp only [value,placement,Three.dot,measure]
    ring
  · next h =>
    unfold side at h
    rcases (show n ≤ X p q g k ∨ n ≤ Y p q g k by omega) with ht|ht <;>
      simp [Nat.sub_eq_zero_of_le ht]

#print axioms primitive_eq
#print axioms placement_eq
end Rectangles.Fast
