import FastBijection
import FastInversion

namespace Rectangles.Fast
open Finset Geometry

theorem label_weight {n : ℕ} (hn : 0 < n) (p q g k : ℕ) :
    ((places n (frame ((p,q),(g,k)))).card:ℤ) = test (placement n) (n-1) p q g k := by
  rw [placement_eq hn]
  simp only [places,frame,width,Geometry.height,card_product,card_range,X,Y]
  rw [add_comm (q*g)]

theorem with_axis {n : ℕ} (hn : 0 < n) :
    ((rectangles n).card:ℤ) =
     ∑ p ∈ pos (n-1), ∑ q ∈ insert 0 (pos (n-1)),
      if p.gcd q = 1 then shape (placement n) (n-1) p q else 0 := by
  rw [label_count,labels,sum_filter,sum_product,sum_product]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases he : p.gcd q = 1
  · simp only [he,ite_true,shape,sum_product,label_weight hn]
  · simp [he]

theorem axis_sum {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ pos (n-1), ((n-i:ℕ):ℤ) = s1 n := by
  have he : ∀ i ∈ pos (n-1), ((n-i:ℕ):ℤ) = (n:ℤ)-i := by
    intro i hi
    have := (mem_pos.mp hi).2
    exact Nat.cast_sub (by omega)
  rw [sum_congr rfl he,sum_sub_distrib,pos_sum1,p1,Nat.sub_add_cancel hn]
  have hc : ∑ _ ∈ pos (n-1), (n:ℤ) = ((n:ℤ)-1)*n := by
    rw [sum_pos_range,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hn,Nat.cast_one]
  rw [hc]
  linarith only [s1_eq n]

theorem axis_layer {n : ℕ} (hn : 0 < n) :
    shape (placement n) (n-1) 1 0 = (s1 n)^2 := by
  simp only [shape,placement_eq hn,X,Y,one_mul,zero_mul,add_zero,Nat.cast_mul]
  rw [pow_two,← axis_sum hn,sum_mul]
  exact sum_congr rfl fun g _ => (mul_sum _ _ _).symm

theorem split_axis {n : ℕ} (hn : 0 < n) :
    ((rectangles n).card:ℤ) = (s1 n)^2 + primitive (placement n) (n-1) := by
  rw [with_axis hn]
  have hz : 0 ∉ pos (n-1) := by simp
  simp only [sum_insert hz,Nat.gcd_zero_right,sum_add_distrib,primitive]
  congr 1
  by_cases ht : 1 ∈ pos (n-1)
  · rw [sum_ite_eq' _ 1,ite_eq_left ht,axis_layer hn]
  · have : n = 1 := by rw [mem_pos] at ht; omega
    subst n
    simp [s1]

#print axioms split_axis
end Rectangles.Fast
