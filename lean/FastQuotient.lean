import FastInterval

namespace Rectangles.Fast

def right (N i : ℕ) := N/(N/(i+1))

theorem endpoint {N i : ℕ} (h : i < N/2) :
    i < right N i ∧ right N i ≤ N/2 := by
  let m := N/(i+1)
  have hm : 2 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < i+1)).mpr (by omega)
  change i < N/m ∧ _
  constructor
  · rw [← Nat.add_one_le_iff,Nat.le_div_iff_mul_le (by omega : 0 < m)]
    exact Nat.mul_div_le N (i+1)
  · change N/m ≤ N/2
    exact Nat.div_le_div_left hm (by decide)

theorem same_quotient {N i d : ℕ} (hl : i < d) (hu : d ≤ right N i) :
    N/d = N/(i+1) := by
  apply le_antisymm (Nat.div_le_div_left hl (by omega))
  rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
  unfold right at hu
  by_cases hm : N/(i+1) = 0
  · simp [hm]
  · rwa [mul_comm,← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm)]

theorem next_quotient {N i : ℕ} (h : i < N/2) :
    N/(right N i + 1) < N/(i+1) := by
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < right N i + 1)]
  have hm : 2 ≤ N/(i+1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < i+1)).mpr (by omega)
  exact Nat.lt_mul_div_succ N (by omega)

#print axioms endpoint
#print axioms same_quotient
#print axioms next_quotient
end Rectangles.Fast
