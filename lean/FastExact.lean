import FastStream
import FastQuotient
import FastPosition

namespace Rectangles.Fast
open ArithmeticFunction Finset

def combine (m : ℕ) (u : Three) :=
  if u = Three.empty then (0:ℤ) else u.dot (raw m)

theorem combine_eq (m : ℕ) (u : Three) : combine m u = u.dot (raw m) := by
  rw [combine]
  split
  · next h => simp [h,Three.empty,Three.dot]
  · rfl

def loop (w : Three) (N b i : ℕ) (s : Buffer) (z : ℤ) : ℤ :=
  if _hi : i < N/2 then
    let j := right N i
    let a := batch w (N/2) b i (j-i) s Three.empty
    loop w N b j a.2 (z + combine (N/(i+1)) a.1)
  else z
termination_by N/2-i
decreasing_by have := endpoint _hi; omega

theorem loop_eq (w : Three) (N b i : ℕ) (s : Buffer) (z : ℤ)
    (hb : 0 < b) (hi : i ≤ N/2) (hs : Good b s) (f : ℕ → ℤ)
    (hf : ∀ d, term w N d (moebius d) = f d) :
    loop w N b i s z = z + (upto f (N/2)-upto f i) := by
  generalize he : N/2-i = u
  induction u using Nat.strong_induction_on generalizing i s z with
  | ind u ih =>
    rw [loop]
    split
    · next hu =>
      let j := right N i
      obtain ⟨hl,hh⟩ := endpoint hu
      have hj : i+(j-i) = j := Nat.add_sub_of_le hl.le
      have hc := batch_eq w (L:=N/2) hb i (j-i) (hj.symm ▸ hh) s hs Three.empty
        (raw (N/(i+1))) f (by
          intro d hd hdu
          rw [hj] at hdu
          rw [← same_quotient hd hdu]
          exact hf d)
      rw [ih (N/2-j) (by unfold j;omega) j _ _ hh hc.1 rfl,combine_eq,hc.2,hj]
      have hzero : Three.empty.dot (raw (N/(i+1))) = 0 := by simp [Three.empty,Three.dot]
      rw [hzero]
      ring
    · next h => rw [show i = N/2 by omega,sub_self,add_zero]

def calculate (n b : ℕ) : ℤ :=
  loop (placement n) (n-1) b 0 Buffer.empty (s1 n ^ 2)

def blockSize (n : ℕ) := min (2^18) (((2*n).log2+1)^4)
def count (n : ℕ) := (calculate n (blockSize n)).toNat

theorem calculate_exact {n b : ℕ} (hn : 0 < n) (hb : 0 < b) :
    calculate n b = ((Geometry.rectangles n).card:ℤ) := by
  rw [calculate,loop_eq _ _ _ _ _ _ hb (Nat.zero_le _) (good_empty b)
    (fun d => term (placement n) (n-1) d (moebius d)) (fun _ => rfl),
    split_axis hn,← primitive_eq]
  simp [upto]

theorem count_exact {n : ℕ} (hn : 0 < n) : count n = (Geometry.rectangles n).card := by
  have hb : 0 < blockSize n := lt_min (by decide) (by positivity)
  rw [count,calculate_exact hn hb,Int.toNat_natCast]

#print axioms loop_eq
#print axioms calculate_exact
#print axioms count_exact
end Rectangles.Fast
