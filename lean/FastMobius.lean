import FastInterval
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace Rectangles.Fast
open Finset ArithmeticFunction

theorem divisor_sum (d : ℕ) :
    ∑ e ∈ d.divisors, moebius e = if d = 1 then 1 else 0 := by
  rw [← coe_zeta_mul_apply,coe_zeta_mul_moebius,ArithmeticFunction.one_apply]

theorem common {N p : ℕ} (hp : p ∈ pos N) (q : ℕ) :
    ∑ e ∈ pos N, (if e ∣ p ∧ e ∣ q then moebius e else 0) =
      if p.gcd q = 1 then 1 else 0 := by
  rw [← divisor_sum,← sum_filter]
  congr 1
  obtain ⟨hp0,hpN⟩ := mem_pos.mp hp
  have hd := Nat.gcd_pos_of_pos_left q hp0
  ext e
  rw [mem_filter,mem_pos,Nat.mem_divisors,Nat.dvd_gcd_iff]
  constructor
  · exact fun h => ⟨h.2,hd.ne'⟩
  · exact fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hp0,(Nat.le_of_dvd hp0 h.1.1).trans hpN⟩,h.1⟩

theorem multiples (N : ℕ) {e : ℕ} (he : 0 < e) (f : ℕ → ℤ) :
    ∑ i ∈ pos (N/e), f (e*i) = ∑ p ∈ pos N, if e ∣ p then f p else 0 := by
  rw [← sum_filter]
  apply sum_bij (fun i _ => e*i)
  · intro i hi
    obtain ⟨hi0,hiN⟩ := mem_pos.mp hi
    rw [Nat.le_div_iff_mul_le he,mul_comm] at hiN
    exact mem_filter.mpr ⟨mem_pos.mpr ⟨Nat.mul_pos he hi0,hiN⟩,dvd_mul_right _ _⟩
  · intro i _ j _ eq
    exact Nat.mul_left_cancel he eq
  · intro p hp
    obtain ⟨h,⟨i,rfl⟩⟩ := mem_filter.mp hp
    obtain ⟨hi0,hiN⟩ := mem_pos.mp h
    refine ⟨i,mem_pos.mpr ⟨Nat.pos_of_mul_pos_left hi0,?_⟩,rfl⟩
    rw [Nat.le_div_iff_mul_le he,mul_comm]
    exact hiN
  · intros; rfl

theorem two_multiples (N : ℕ) {e : ℕ} (he : 0 < e) (f : ℕ → ℕ → ℤ) :
    ∑ i ∈ pos (N/e), ∑ j ∈ pos (N/e), f (e*i) (e*j) =
      ∑ p ∈ pos N, ∑ q ∈ pos N, if e ∣ p ∧ e ∣ q then f p q else 0 := by
  rw [multiples N he (fun p => ∑ j ∈ pos (N/e), f p (e*j))]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : e ∣ p
  · simp [hp,multiples N he (f p)]
  · simp [hp]

theorem invert (N : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ e ∈ pos N, moebius e * ∑ i ∈ pos (N/e), ∑ j ∈ pos (N/e), f (e*i) (e*j) =
      ∑ p ∈ pos N, ∑ q ∈ pos N, if p.gcd q = 1 then f p q else 0 := by
  have he : ∀ e ∈ pos N,
      moebius e * (∑ i ∈ pos (N/e), ∑ j ∈ pos (N/e), f (e*i) (e*j)) =
      ∑ p ∈ pos N, ∑ q ∈ pos N, (if e ∣ p ∧ e ∣ q then moebius e else 0)*f p q := by
    intro e he
    rw [two_multiples N (mem_pos.mp he).1 f]
    simp only [mul_sum,mul_ite,ite_mul,mul_zero,zero_mul]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_mul,common hp]
  simp [ite_mul]

#print axioms invert
end Rectangles.Fast
