import Packets

namespace Rectangles.Compact
open Finset Rectangles.Subpower

lemma eval_bound (r X B j : ℕ) (d : ℕ → ℕ)
    (hj : j ≤ X) (hX : 2 ≤ X) (hB : 0 < B) (hd : ∀ i, d i < B) :
    (∑ i ∈ range r, d i * j^i) < B * X^r := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [sum_range_succ, pow_succ, ← Nat.mul_assoc]
    have h := Nat.mul_le_mul (hd r).le (Nat.pow_le_pow_left hj r)
    have h' := Nat.mul_le_mul_left (B * X^r) hX
    omega

theorem packet_fits {r b f x u j : ℕ}
    (hf : 2*r+1 < 2^f) (hj : j ≤ 2*r+1) :
    packet r b x u j < 2^(b+r*f) := by
  rw [pow_add, Nat.mul_comm r f, pow_mul]
  exact eval_bound _ _ _ _ _ (by omega) (by omega) (by positivity)
    (fun _ => Nat.mod_lt _ (by positivity))

def compactCheck {B : ℕ} (n r b : ℕ) (w : Data B) : Prop :=
  0 < w.1.1.1.val ∧ 0 < w.1.2.2.val ∧
  checks r b w.1.1.1.val w.1.1.2.val w.1.2.1.val w.1.2.2.val ∧
  w.2.1.val + w.1.1.1.val + w.1.2.1.val < n ∧
  w.2.2.val + w.1.1.2.val + w.1.2.2.val < n

theorem compactCheck_iff {n r b f B : ℕ} (hr : 0 < r) (hf : 2*r+1 < 2^f)
    (hb : 2*f+3 ≤ b) (hB : B ≤ r*(r*b)) (w : Data B) :
    compactCheck n r b w ↔ check n w := by
  have ht (x : Word B) : x.val < 2^(r*(r*b)) :=
    x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hB)
  unfold compactCheck check
  rw [checks_exact hr hf hb (ht _) (ht _) (ht _) (ht _)]

def columnTest (r b a v c d : ℕ) :=
  (List.range (2*r+1)).all fun j =>
    let P := 2^(r*b)-(j+1)
    (column r b a (j+1) * column r b c (j+1)) % P ==
      (column r b v (j+1) * column r b d (j+1)) % P

theorem test_correct (r b a v c d : ℕ) :
    columnTest r b a v c d = true ↔ checks r b a v c d := by
  simp [columnTest, checks, Nat.ModEq]

def accepts {B : ℕ} (n r b : ℕ) (w : Data B) : Bool :=
  let a := w.1.1.1.val
  let v := w.1.1.2.val
  let c := w.1.2.1.val
  let d := w.1.2.2.val
  0 < a && 0 < d && columnTest r b a v c d &&
    w.2.1.val + a + c < n && w.2.2.val + v + d < n

theorem accepts_iff {n B r b : ℕ} (w : Data B) :
    accepts n r b w = true ↔ compactCheck n r b w := by
  simp [accepts, test_correct, compactCheck, and_assoc]

/-- The semantics of the modular predicate, before contracting it. -/
noncomputable def target (n B r b : ℕ) :=
  ((univ : Finset (Data B)).filter fun w => accepts n r b w = true).card

theorem modular_rectangles {n B r b f : ℕ} (hn : n ≤ 2^B)
    (hr : 0 < r) (hf : 2*r+1 < 2^f) (hb : 2*f+3 ≤ b) (hB : B ≤ r*(r*b)) :
    target n B r b = (Geometry.rectangles n).card := by
  rw [← exact_count n hn, target, solutions]
  congr 1
  ext w
  simp only [mem_filter, accepts_iff, compactCheck_iff hr hf hb hB]

theorem modular_recover {n r b f : ℕ}
    (hr : 0 < r) (hf : 2*r+1 < 2^f) (hb : 2*f+3 ≤ b) (hB : bits n ≤ r*(r*b)) :
    target n (bits n) r b % 2^(6*bits n+1) = (Geometry.rectangles n).card := by
  rw [modular_rectangles (inputFits n) hr hf hb hB]
  exact Nat.mod_eq_of_lt ((exact_bound n (inputFits n)).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))

#print axioms packet_fits
#print axioms modular_rectangles
#print axioms modular_recover
end Rectangles.Compact
