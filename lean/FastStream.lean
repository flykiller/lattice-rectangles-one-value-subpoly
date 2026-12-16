import FastSieve
import FastInversion

namespace Rectangles.Fast
open ArithmeticFunction Finset

structure Buffer where
  lo : ℕ
  hi : ℕ
  data : Array Residue

def Buffer.empty : Buffer := ⟨0,0,#[]⟩

def Buffer.fill (last block d : ℕ) : Buffer :=
  let lo := d-1
  let hi := min last (lo+block)
  ⟨lo,hi,sieve lo hi⟩

def Buffer.advance (s : Buffer) (last block d : ℕ) : Buffer :=
  if s.lo < d ∧ d ≤ s.hi then s else Buffer.fill last block d

def Buffer.atD (s : Buffer) (d : ℕ) := read s.lo d s.data

structure Good (b : ℕ) (s : Buffer) : Prop where
  size : s.data.size ≤ b
  correct : ∀ d, s.lo < d → d ≤ s.hi → s.atD d = moebius d

theorem good_empty (b : ℕ) : Good b Buffer.empty :=
  ⟨Nat.zero_le _,by simp [Buffer.empty]; omega⟩

theorem good_fill (L b d : ℕ) : Good b (Buffer.fill L b d) := by
  constructor
  · simp only [Buffer.fill,sieve_size]
    omega
  · exact fun _ hl hh => sieve_read hl hh

theorem Good.advance {b : ℕ} {s : Buffer} (hs : Good b s) {d L : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hu : d ≤ L) :
    Good b (s.advance L b d) ∧ (s.advance L b d).atD d = moebius d := by
  unfold Buffer.advance
  split
  · next h => exact ⟨hs,hs.correct d h.1 h.2⟩
  · exact ⟨good_fill L b d,(good_fill L b d).correct d
      (by simp only [Buffer.fill];omega) (by simp only [Buffer.fill];omega)⟩

def batch (w : Three) (L b : ℕ) : ℕ → ℕ → Buffer → Three → Three × Buffer
  | _, 0, s, a => (a,s)
  | i, r+1, s, a =>
    let t := s.advance L b (i+1)
    batch w L b (i+1) r t (a.plus (factor w (i+1) (t.atD (i+1))))

def upto (f : ℕ → ℤ) (i : ℕ) := ∑ d ∈ pos i, f d

theorem upto_succ (f : ℕ → ℤ) (i : ℕ) : upto f (i+1) = upto f i + f (i+1) :=
  sum_pos_add i f

theorem batch_eq (w : Three) {L b : ℕ} (hb : 0 < b) (i r : ℕ) (hr : i+r ≤ L)
    (s : Buffer) (hs : Good b s) (a z : Three) (f : ℕ → ℤ)
    (hf : ∀ d, i < d → d ≤ i+r → (factor w d (moebius d)).dot z = f d) :
    Good b (batch w L b i r s a).2 ∧
    (batch w L b i r s a).1.dot z = a.dot z + (upto f (i+r)-upto f i) := by
  induction r generalizing i s a with
  | zero => simp [batch,hs]
  | succ r ih =>
    let t := s.advance L b (i+1)
    obtain ⟨ht,hv⟩ := hs.advance hb (Nat.succ_pos i) (by omega : i+1 ≤ L)
    have hh := ih (i+1) (by omega) t ht (a.plus (factor w (i+1) (t.atD (i+1))))
      (fun d hd hu => hf d (by omega) (by omega))
    rw [batch]
    refine ⟨hh.1,?_⟩
    rw [hh.2,Three.dot_comm _ z,Three.dot_plus,Three.dot_comm z a,Three.dot_comm z,
        show t.atD (i+1) = moebius (i+1) from hv,hf _ (by omega) (by omega),
        show i+1+r = i+r.succ by omega,upto_succ f i]
    ring

#print axioms batch_eq
end Rectangles.Fast
