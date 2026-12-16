import FastRaw

namespace Rectangles.Fast
open Finset

def test (w : Three) (m p q g k : ℕ) :=
  if side p q g k ≤ m then value w p q g k else 0

def marked (w : Three) (m p q g k : ℕ) : ℤ :=
  ord q p * (ord k g * ord p g * test w m p q g k)

theorem marked_region (w : Three) (m : ℕ) {p q g k : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hg : 0 < g) (hk : 0 < k) :
    (if p ≤ m.sqrt then if q ≤ cap m p then if k ≤ stop m p q then
     if g ≤ upper m p q k then sorted w p q g k else 0 else 0 else 0 else 0) =
    marked w m p q g k := by
  by_cases hqp : q ≤ p
  case neg => simp [sorted,marked,ord_zero (not_le.mp hqp)]
  by_cases hkg : k ≤ g
  case neg => simp [sorted,marked,ord_zero (not_le.mp hkg)]
  by_cases hpg : p ≤ g
  case neg => simp [sorted,marked,ord_zero (not_le.mp hpg)]
  have he := side_sorted hqp hkg
  by_cases hx : X p q g k ≤ m
  · obtain ⟨ha,hb⟩ := cap_ok hk hqp hpg hx
    have hc := (upper_iff hp hg).mpr hx
    have hd := (stop_iff hp hq hk).mpr ((max_le hpg hkg).trans hc)
    simp [ha,hb,hc,hd,marked,test,he,hx,sorted]
  · have hc := mt (upper_iff (m:=m) (q:=q) (k:=k) hp hg).mp hx
    simp [hc,hx,marked,test,he]

theorem guard_sum (P : Prop) [Decidable P] (n : ℕ) (f : ℕ → ℤ) :
    (if P then ∑ x ∈ pos n, f x else 0) = ∑ x ∈ pos n, if P then f x else 0 := by
  rw [sum_ite_irrel]
  simp

theorem dot_region (w : Three) (m : ℕ) :
    w.dot (raw m) =
      ∑ p ∈ pos m, ∑ q ∈ pos m, ∑ k ∈ pos m, ∑ g ∈ pos m, marked w m p q g k := by
  have hc (p : ℕ) : cap m p ≤ m := (min_le_right _ _).trans (Nat.sub_le _ _)
  have ht (p q : ℕ) : stop m p q ≤ m := (min_le_left _ _).trans (Nat.div_le_self _ _)
  have hu (p q k : ℕ) : upper m p q k ≤ m :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  rw [dot_raw,sum_pos_clip (Nat.sqrt_le_self m)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_pos_clip (hc p),guard_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_pos_clip (ht p q),guard_sum,guard_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_pos_clip (hu p q k),guard_sum,guard_sum,guard_sum]
  exact sum_congr rfl fun g hg => marked_region w m (mem_pos.mp hp).1 (mem_pos.mp hq).1
    (mem_pos.mp hg).1 (mem_pos.mp hk).1

#print axioms dot_region
end Rectangles.Fast
