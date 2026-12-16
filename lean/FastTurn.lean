import FastMoments

/- The six identities for transposition. Scaling by 2 or 6 keeps every
   algebraic identity integral, including when a height is zero. -/
namespace Rectangles.Fast
open Finset

variable {n h : ℕ} {y z : ℕ → ℤ}

theorem Tiles.cross_closed (ht : Tiles n h y z) (f g : ℕ → ℤ) (F G : ℤ → ℤ)
    (hf : ∀ a : ℕ, ∑ i ∈ range a, f i = F a)
    (hg : ∀ a : ℕ, ∑ j ∈ range a, g j = G a) :
    (∑ i ∈ range n, f i * G (y i)) + (∑ j ∈ range h, g j * F (z j)) = F n * G h := by
  have he := ht.cross f g
  simp only [hf,hg] at he
  rw [← he]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [Int.toNat_of_nonneg (ht.row i (mem_range.mp hi)).1]
  · apply sum_congr rfl
    intro j hj
    rw [Int.toNat_of_nonneg (ht.col j (mem_range.mp hj)).1]

theorem double_sum (n : ℕ) :
    ∑ i ∈ range n, 2*(i:ℤ) = (n:ℤ)^2-n := by rw [← mul_sum,times1]; ring

theorem six_sum (n : ℕ) :
    ∑ i ∈ range n, 6*(i:ℤ)^2 = 2*(n:ℤ)^3-3*(n:ℤ)^2+n := by rw [← mul_sum,times2]; ring

private theorem sub_reverse (a b c : ℤ) : a - b = c ↔ b = a - c := by omega

theorem Tiles.turn_ok (ht : Tiles n h y z) : Fast.turn n h (totals h z) = totals n y := by
  have h₁ := ht.cross_closed (fun _ => 1) (fun _ => 1) id id one_sum one_sum
  have h₂ := ht.cross_closed (fun i => 2*(i:ℤ)) (fun _ => 1) (fun t => t^2-t) id
    double_sum one_sum
  have h₃ := ht.cross_closed (fun _ => 1) (fun i => 2*(i:ℤ)+1) id (fun t => t^2)
    one_sum odd_sum
  have h₄ := ht.cross_closed (fun i => 6*(i:ℤ)^2) (fun _ => 1)
    (fun t => 2*t^3-3*t^2+t) id six_sum one_sum
  have h₅ := ht.cross_closed (fun i => 2*(i:ℤ)) (fun i => 2*(i:ℤ)+1)
    (fun t => t^2-t) (fun t => t^2) double_sum odd_sum
  have h₆ := ht.cross_closed (fun _ => 1) (fun i => 3*(i:ℤ)^2+3*(i:ℤ)+1) id
    (fun t => t^3) one_sum delta_sum
  simp only [id_eq,one_mul,add_mul,mul_sub,mul_assoc,sum_add_distrib,sum_sub_distrib,
    ← mul_sum] at h₁ h₂ h₃ h₄ h₅ h₆
  have hi := congrArg (fun x : ℤ => x*h) (s1_eq n)
  have hii := congrArg (fun x : ℤ => x*h) (s2_eq n)
  have hhh := congrArg (fun x : ℤ => x*(h:ℤ)^2) (s1_eq n)
  simp only [Fast.turn,totals,Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [h₁]
  · rw [sub_reverse]
    apply Int.ediv_eq_of_eq_mul_right (by decide)
    linarith only [h₂,hi]
  · linarith only [h₃]
  · rw [sub_reverse]
    apply Int.ediv_eq_of_eq_mul_right (by decide)
    linarith only [h₄,hii]
  · rw [sub_reverse]
    apply Int.ediv_eq_of_eq_mul_right (by decide)
    linarith only [h₅,hhh]
  · linarith only [h₆]

#print axioms Tiles.turn_ok
end Rectangles.Fast
