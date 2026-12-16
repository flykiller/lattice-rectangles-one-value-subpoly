import FastFour

namespace Rectangles.Fast
open Finset

/-- Order by a key. Equal keys need not come from equal objects. -/
def ord (a b : ℕ) : ℤ := if a = b then 1 else if a < b then 2 else 0

theorem ord_add (a b : ℕ) : ord a b + ord b a = 2 := by
  unfold ord
  split_ifs <;> omega

theorem ord_zero {a b : ℕ} (h : b < a) : ord a b = 0 := by
  simp [ord,ne_of_gt h,not_lt.mpr h.le]

theorem ord_nonzero {a b : ℕ} (h : ord a b ≠ 0) : a ≤ b := by
  by_contra ht
  exact h (ord_zero (by omega))

theorem ord_weight (p k g : ℕ) (r : ℤ) :
    4*r - 4*(if g ≤ max p k then r else 0) + 2*(if g = max p k then r else 0) -
      (if g = max p k then (if p = k then r else 0) else 0) = ord k g * ord p g * r := by
  rcases lt_trichotomy p k with h|h|h
  · rw [max_eq_right h.le, ite_eq_right h.ne]
    rcases lt_trichotomy g k with t | rfl | t
    · simp [ord_zero t,t.le,t.ne]
    · simp [ord,h,h.ne]
    · have hp := h.trans t
      simp [ord,not_le.mpr t,t.ne',t.ne,t,hp.ne,hp]
  · subst k
    rcases lt_trichotomy g p with t | rfl | t
    · simp [ord_zero t,t.le,t.ne]
    · simp [ord]; ring
    · simp [ord,not_le.mpr t,t.ne',t.ne,t]
  · rw [max_eq_left h.le,ite_eq_right h.ne']
    rcases lt_trichotomy g p with t | rfl | t
    · simp [ord_zero t,t.le,t.ne]
    · simp [ord,h,h.ne]
    · have hk := h.trans t
      simp [ord,not_le.mpr t,t.ne',t.ne,t,hk.ne,hk]

theorem row_sorted (w : Four) (p k u : ℕ) (hp : 0 < p) (hu : max p k ≤ u) :
    4*w.eval (row u k)-w.eval (edge (max p k) k) -
      (if p = k then w.eval (point (max p k) k) else 0) =
      ∑ g ∈ pos u, ord k g * ord p g * w.eval (point g k) := by
  have hz : max p k ∈ pos u := mem_pos.mpr ⟨by omega,hu⟩
  have hs (f : ℕ → ℤ) : f (max p k) = ∑ g ∈ pos u, if g = max p k then f g else 0 := by
    simp [hz]
  rw [eval_edge,eval_row,eval_row,sum_pos_clip hu,show ∀ x y z : ℤ, x-(y-z) = x-y+z by intros;ring]
  rw [hs (fun g => if p = k then w.eval (point g k) else 0),
      hs (fun g => w.eval (point g k)),mul_sum,mul_sum,mul_sum,
      ← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun g _ => ord_weight p k g _

#print axioms row_sorted
end Rectangles.Fast
