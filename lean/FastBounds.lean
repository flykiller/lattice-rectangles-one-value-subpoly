import FastBoundary

namespace Rectangles.Fast
open Finset

def X (p q g k : ℕ) := p*g+q*k
def Y (p q g k : ℕ) := p*k+q*g
def side (p q g k : ℕ) := max (X p q g k) (Y p q g k)
def stop (m p q : ℕ) := min (m/(p+q)) ((m-p*p)/q)
def upper (m p q k : ℕ) := (m-q*k)/p
def cap (m p : ℕ) := min p (m-p*p)

variable {m p q g k : ℕ}

theorem side_sorted (hq : q ≤ p) (hk : k ≤ g) : side p q g k = X p q g k := by
  refine max_eq_left ?_
  unfold X Y
  have ha := Nat.mul_le_mul_right (g-k) hq
  rw [Nat.mul_sub,Nat.mul_sub] at ha
  have hb := Nat.mul_le_mul_left p hk
  omega

theorem upper_iff (hp : 0 < p) (hg : 0 < g) :
    g ≤ upper m p q k ↔ X p q g k ≤ m := by
  rw [upper,Nat.le_div_iff_mul_le hp,X,mul_comm p g]
  have := Nat.mul_pos hg hp
  omega

theorem stop_iff (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) :
    k ≤ stop m p q ↔ max p k ≤ upper m p q k := by
  rw [stop,le_min_iff,Nat.le_div_iff_mul_le (by omega : 0 < p+q),
    Nat.le_div_iff_mul_le hq,max_le_iff,upper_iff hp hp,upper_iff hp hk,
    X,X,mul_add,mul_comm k q,mul_comm k p]
  have := Nat.mul_pos hq hk
  omega

theorem cap_ok (hk : 0 < k)
    (hqp : q ≤ p) (hpg : p ≤ g) (ht : X p q g k ≤ m) :
    p ≤ Nat.sqrt m ∧ q ≤ cap m p := by
  have ha := Nat.mul_le_mul_left p hpg
  have hb := Nat.mul_le_mul_left q (show 1 ≤ k by omega)
  rw [mul_one] at hb
  rw [Nat.le_sqrt,cap,le_min_iff]
  unfold X at ht
  omega

theorem upper_stair (hp : 0 < p) (hq : 0 < q) (i : ℕ) (hi : i < stop m p q) :
    stair p (-(q:ℤ)) ((m:ℤ)-q) i = (upper m p q (i+1):ℤ) := by
  have hb := ((stop_iff hp hq (Nat.succ_pos i)).mp hi)
  have he := (upper_iff hp hp).mp (le_of_max_le_left hb)
  unfold X at he
  rw [stair,upper,Int.natCast_ediv,Nat.cast_sub (show q*(i+1) ≤ m from le_trans (Nat.le_add_left _ _) he),
    Nat.cast_mul,Nat.cast_succ]
  congr 1
  ring

def slab (m p q : ℕ) :=
  let h := stop m p q
  clip p h (stackRun h p (-(q:ℤ)) ((m:ℤ)-q))

theorem eval_slab (w : Four) (m : ℕ) (hp : 0 < p) (hq : 0 < q) :
    w.eval (slab m p q) =
      ∑ k ∈ pos (stop m p q), ∑ g ∈ pos (upper m p q k),
        ord k g * ord p g * w.eval (point g k) := by
  have ht := totals_same (n:=stop m p q) (f:=stair p (-(q:ℤ)) ((m:ℤ)-q))
    (g:=fun i => (upper m p q (i+1):ℤ)) (upper_stair hp hq)
  simp only [slab,stack_ok _ _ _ _ hp,ht]
  exact eval_clip w p _ (upper m p q) hp fun k hk =>
    (stop_iff hp hq (mem_pos.mp hk).1).mp (mem_pos.mp hk).2

#print axioms eval_slab
#print axioms stop_iff
end Rectangles.Fast
