import FastPowers

/- Partition an n-by-h rectangle into two staircases, retaining weights. -/
namespace Rectangles.Fast
open Finset

structure Tiles (n h : ℕ) (y z : ℕ → ℤ) : Prop where
  row : ∀ i < n, 0 ≤ y i ∧ y i ≤ h
  col : ∀ j < h, 0 ≤ z j ∧ z j ≤ n
  turn : ∀ i < n, ∀ j < h, (j:ℤ) < y i ↔ z j ≤ i

theorem cut_sum (f : ℕ → ℤ) {n : ℕ} {a : ℤ} (ha : a ≤ n) :
    ∑ i ∈ range a.toNat, f i = ∑ i ∈ range n, if (i:ℤ) < a then f i else 0 := by
  rw [← sum_filter]
  have he : range a.toNat = (range n).filter (fun i : ℕ => (i:ℤ) < a) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he]

variable {n h : ℕ} {y z : ℕ → ℤ}

theorem Tiles.cross (ht : Tiles n h y z) (f g : ℕ → ℤ) :
    (∑ i ∈ range n, f i * ∑ j ∈ range (y i).toNat, g j) +
    (∑ j ∈ range h, g j * ∑ i ∈ range (z j).toNat, f i) =
    (∑ i ∈ range n, f i) * ∑ j ∈ range h, g j := by
  have hr : ∀ i ∈ range n, (∑ j ∈ range (y i).toNat, g j) =
      ∑ j ∈ range h, if (j:ℤ) < y i then g j else 0 :=
    fun i hi => cut_sum g (ht.row i (mem_range.mp hi)).2
  have hc : ∀ j ∈ range h, (∑ i ∈ range (z j).toNat, f i) =
      ∑ i ∈ range n, if (i:ℤ) < z j then f i else 0 :=
    fun j hj => cut_sum f (ht.col j (mem_range.mp hj)).2
  rw [sum_congr rfl (fun i hi => congrArg (f i * ·) (hr i hi)),
    sum_congr rfl (fun j hj => congrArg (g j * ·) (hc j hj))]
  rw [sum_mul]
  simp only [mul_sum]
  rw [sum_comm (s:=range h) (t:=range n),← sum_add_distrib]
  refine sum_congr rfl (fun i hi => ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun j hj => ?_)
  simp only [ht.turn i (mem_range.mp hi) j (mem_range.mp hj)]
  rcases le_or_gt (z j) i with he|he
  · simp [he,not_lt.mpr he]
  · simp [he,not_le.mpr he,mul_comm]

#print axioms Tiles.cross
end Rectangles.Fast
