import FastTies
import FastFull

namespace Rectangles.Fast
open Finset

def strips (p h : ℕ) (s : Four) : Four :=
  let a := min p h
  (s.minus (low p a)).minus ((high h).minus (high a))

def fixTies (p h : ℕ) (s : Four) : Four :=
  if p ≤ h then s.minus (point p p) else s

def clip (p h : ℕ) (z : Six) := fixTies p h (strips p h (body z))

theorem eval_strips (w : Four) (p h : ℕ) (s : Four) :
    w.eval (strips p h s) = w.eval s - ∑ k ∈ pos h, w.eval (edge (max p k) k) := by
  simp only [strips,Four.eval_minus,eval_low,eval_high]
  rw [show ∀ x a b c : ℤ, x-a-(b-c) = x-(a+(b-c)) by intros;ring]
  rw [sum_pos_clip (min_le_right p h),sum_pos_clip (min_le_right p h),
      ← sum_sub_distrib,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hi := (mem_pos.mp hk).2
  rcases le_or_gt k p with ht|ht
  · simp [max_eq_left ht,le_min ht hi]
  · have hn : ¬ k ≤ min p h := by omega
    simp [max_eq_right ht.le,hn]

theorem eval_fixTies (w : Four) (p h : ℕ) (hp : 0 < p) (s : Four) :
    w.eval (fixTies p h s) = w.eval s -
      ∑ k ∈ pos h, if p = k then w.eval (point (max p k) k) else 0 := by
  by_cases hh : p ≤ h
  · have hp' : p ∈ pos h := mem_pos.mpr ⟨hp,hh⟩
    simp [fixTies,hh,Four.eval_minus,hp']
  · have hp' : p ∉ pos h := by simp [hh]
    simp [fixTies,hh,hp']

theorem eval_clip (w : Four) (p h : ℕ) (y : ℕ → ℕ)
    (hp : 0 < p) (hy : ∀ k ∈ pos h, max p k ≤ y k) :
    w.eval (clip p h (totals h (fun i => (y (i+1):ℤ)))) =
      ∑ k ∈ pos h, ∑ g ∈ pos (y k), ord k g * ord p g * w.eval (point g k) := by
  rw [clip,eval_fixTies _ _ _ hp,eval_strips,eval_body,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl (fun k hk => row_sorted w p k _ hp (hy k hk))

#print axioms eval_clip
end Rectangles.Fast
