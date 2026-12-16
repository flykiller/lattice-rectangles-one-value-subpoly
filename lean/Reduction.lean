import Corners

/- The geometry interface is the one used by the single-value problem.
   All products and sums below are exact natural-number operations.
   There is no quotient by rotations and no choice of ordering oracle. -/
namespace Rectangles.Subpower
open Finset Geometry

abbrev Word (B : ℕ) := Fin (2 ^ B)
abbrev Data (B : ℕ) :=
  ((Word B × Word B) × (Word B × Word B)) × (Word B × Word B)

variable {B : ℕ}

def frame (w : Data B) : Frame :=
  ((w.1.1.1.val, w.1.1.2.val), (w.1.2.2.val, w.1.2.1.val))

def origin (w : Data B) : Pair := (w.2.1.val, w.2.2.val)

def check (n : ℕ) (w : Data B) : Prop :=
  0 < w.1.1.1.val ∧ 0 < w.1.2.2.val ∧
  w.1.1.1.val * w.1.2.1.val = w.1.1.2.val * w.1.2.2.val ∧
  w.2.1.val + w.1.1.1.val + w.1.2.1.val < n ∧
  w.2.2.val + w.1.1.2.val + w.1.2.2.val < n

theorem check_iff (n : ℕ) (w : Data B) :
    check n w ↔ Valid (frame w) ∧ origin w ∈ places n (frame w) := by
  simp only [check, Valid, frame, origin, places, mem_product, mem_range, width, height]
  omega

noncomputable def solutions (n B : ℕ) : Finset (Data B) := by
  classical
  exact univ.filter (check n)

theorem memSolutions {n : ℕ} {w : Data B} :
    w ∈ solutions n B ↔ Valid (frame w) ∧ origin w ∈ places n (frame w) := by
  classical
  simp only [solutions, mem_filter, mem_univ, true_and, check_iff]

theorem realize {n : ℕ} (hn : n ≤ 2 ^ B) (f : Frame) (t : Pair)
    (ht : t ∈ places n f) : ∃ w : Data B, frame w = f ∧ origin w = t := by
  simp only [places, mem_product, mem_range, width, height] at ht
  exact ⟨(((⟨f.1.1,by omega⟩,⟨f.1.2,by omega⟩),
           (⟨f.2.2,by omega⟩,⟨f.2.1,by omega⟩)),
           (⟨t.1,by omega⟩,⟨t.2,by omega⟩)), rfl, rfl⟩

theorem exact_count (n : ℕ) (hn : n ≤ 2 ^ B) :
    (solutions n B).card = (rectangles n).card := by
  apply Finset.card_bij (fun w _ => draw (frame w) (origin w))
  · intro w hw
    obtain ⟨hf,ht⟩ := memSolutions.mp hw
    exact memRectangles.mpr ⟨⟨(fits _ _ _).mpr ht, drawCard hf _⟩, drawRect hf _⟩
  · intro w hw v hv eq
    obtain ⟨he,ht⟩ := drawUnique (memSolutions.mp hw).1 (memSolutions.mp hv).1 eq
    simp only [frame,origin,Prod.ext_iff,Fin.ext_iff] at he ht ⊢
    tauto
  · intro S hS
    obtain ⟨⟨hsub,_⟩,hrect⟩ := memRectangles.mp hS
    obtain ⟨f,t,hf,rfl⟩ := representation hrect
    have ht := (fits n f t).mp hsub
    obtain ⟨w,hw,hu⟩ := realize hn f t ht
    exact ⟨w,memSolutions.mpr (by rw [hw,hu]; exact ⟨hf,ht⟩), by rw [hw,hu]⟩

theorem exact_bound (n : ℕ) (hn : n ≤ 2 ^ B) :
    (rectangles n).card ≤ 2 ^ (6 * B) := by
  rw [← exact_count n hn]
  refine (Finset.card_le_univ _).trans_eq ?_
  simp only [Data, Word, Fintype.card_prod, Fintype.card_fin]
  rw [mul_comm 6 B, pow_mul]
  ring

theorem recover (n : ℕ) (hn : n ≤ 2 ^ B) :
    (solutions n B).card % (2 ^ (6 * B + 1)) = (rectangles n).card := by
  rw [exact_count n hn]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (exact_bound n hn)
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))

#print axioms exact_count
#print axioms recover

end Rectangles.Subpower
