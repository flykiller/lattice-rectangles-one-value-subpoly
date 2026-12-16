import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- The divisors can share prime factors. A finite difference on consecutive
   intervals is enough. There is no primality or coprimality oracle. -/
namespace Rectangles.Compact
open Finset

def block (a m : ℕ) := ∏ i ∈ range m, (a+i)

lemma block_right (a m : ℕ) : block a (m+1) = block a m * (a+m) :=
  prod_range_succ _ _

lemma block_left (a m : ℕ) : block a (m+1) = block (a+1) m * a := by
  unfold block
  rw [prod_range_succ']
  simp [add_left_comm, add_comm]

theorem consecutive_dvd (k a D : ℕ) (h : ∀ i ≤ k, a+i ∣ D) :
    block a (k+1) ∣ k.factorial * D := by
  induction k generalizing a with
  | zero => simpa [block] using h 0 (Nat.zero_le _)
  | succ k ih =>
    have left := ih a (fun i hi => h i (by omega))
    have right := ih (a+1) (fun i hi => by
      rw [show a+1+i = a+(i+1) by omega]
      exact h (i+1) (by omega))
    have d1 : block a (k+1+1) ∣ k.factorial * D * (a+(k+1)) := by
      rw [block_right]
      exact mul_dvd_mul left (dvd_refl _)
    have d2 : block a (k+1+1) ∣ k.factorial * D * a := by
      rw [block_left]
      exact mul_dvd_mul right (dvd_refl _)
    rw [mul_add] at d1
    have sub := Nat.dvd_sub d1 d2
    rw [Nat.add_sub_cancel_left] at sub
    rw [Nat.factorial_succ, show (k+1) * k.factorial * D = k.factorial * D * (k+1) by ring]
    exact sub

lemma block_min (a k : ℕ) : a^k ≤ block a k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [pow_succ, block_right]
    exact Nat.mul_le_mul ih (by omega)

theorem separation {k a U x y : ℕ} (size : k.factorial * U ≤ block a (k+1))
    (hx : x < U) (hy : y < U) (h : ∀ i ≤ k, x ≡ y [MOD a+i]) : x = y := by
  have oneWay (u v : ℕ) (hv : v < U) (hmod : ∀ i ≤ k, u ≡ v [MOD a+i]) : v ≤ u := by
    by_contra! hlt
    have hd := consecutive_dvd k a (v-u) (fun i hi => (hmod i hi).dvd')
    have pos := Nat.mul_pos (Nat.factorial_pos k) (Nat.sub_pos_of_lt hlt)
    have lt := Nat.mul_lt_mul_of_pos_left (show v-u < U by omega) (Nat.factorial_pos k)
    exact (not_lt_of_ge ((size.trans (Nat.le_of_dvd pos hd)))) lt
  exact le_antisymm (oneWay y x hx (fun i hi => (h i hi).symm)) (oneWay x y hy h)

theorem block_large {r m f : ℕ} (hr : 0 < r) (hf : 2*r+1 < 2^f)
    (hm : 2*r*f + 2*r + 1 ≤ m) :
    (2*r).factorial * 2^(2*r*m) ≤ block (2^m-(2*r+1)) (2*r+1) := by
  have hm' : f ≤ m-1 := by
    have := Nat.le_mul_of_pos_left f (show 0 < 2*r by omega)
    omega
  have base : 2^(m-1) ≤ 2^m - (2*r+1) := by
    have hq := hf.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hm')
    have hd : 2^m = 2^(m-1)*2 := by rw [← pow_succ, show m-1+1=m by omega]
    omega
  calc
    _ ≤ (2^f)^(2*r) * 2^(2*r*m) := Nat.mul_le_mul_right _
      ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _))
    _ ≤ (2^(m-1))^(2*r+1) := by
      rw [← pow_mul, ← pow_add, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have hd : (m-1)*(2*r+1)+(2*r+1) = m*(2*r+1) := by
        rw [← Nat.succ_mul, show (m-1).succ=m by omega]
      nlinarith
    _ ≤ (2^m-(2*r+1))^(2*r+1) := Nat.pow_le_pow_left base _
    _ ≤ _ := block_min _ _

theorem moduli_exact {r m f x y : ℕ} (hr : 0 < r) (hf : 2*r+1 < 2^f)
    (hm : 2*r*f + 2*r + 1 ≤ m) (hx : x < 2^(2*r*m)) (hy : y < 2^(2*r*m)) :
    (∀ j ∈ range (2*r+1), x ≡ y [MOD 2^m-(j+1)]) ↔ x = y := by
  refine ⟨fun h => separation (block_large hr hf hm) hx hy ?_, ?_⟩
  · intro i hi
    have hq : 2*r+1 ≤ 2^m :=
      hf.le.trans (Nat.pow_le_pow_right (by decide) (by
        have := Nat.le_mul_of_pos_left f (show 0 < 2*r by omega)
        omega))
    have h' := h (2*r-i) (mem_range.mpr (by omega))
    rw [show 2^m-(2*r-i+1)=2^m-(2*r+1)+i by omega] at h'
    exact h'
  · rintro rfl j _
    exact Nat.ModEq.refl _

#print axioms consecutive_dvd
#print axioms moduli_exact
end Rectangles.Compact
