import FastOrder

namespace Rectangles.Fast
open Finset

def scale (w : Three) (e : ℕ) : Three := ⟨w.c,w.s*e,w.t*(e:ℤ)^2⟩

def shape (w : Three) (N p q : ℕ) :=
  ∑ g ∈ pos N, ∑ k ∈ pos N, test w N p q g k

theorem scalar (w : Three) (N p q g k : ℕ) {e : ℕ} (he : 0 < e) :
    test (scale w e) (N/e) p q g k = test w N (e*p) (e*q) g k := by
  have hx : X (e*p) (e*q) g k = e * X p q g k := by unfold X; ring
  have hy : Y (e*p) (e*q) g k = e * Y p q g k := by unfold Y; ring
  have hb : side p q g k ≤ N/e ↔ side (e*p) (e*q) g k ≤ N := by
    rw [side,side,hx,hy,max_le_iff,max_le_iff,Nat.le_div_iff_mul_le he,
      Nat.le_div_iff_mul_le he,mul_comm e,mul_comm e]
  rw [test,test]
  split
  · next ht =>
    rw [ite_eq_left (hb.mp ht)]
    simp only [value,hx,hy,Three.dot,measure,scale,Nat.cast_mul]
    ring
  · next ht => rw [ite_eq_right (mt hb.mpr ht)]

theorem too_big (w : Three) {m p q g k : ℕ} (hp : 0 < p) (h : m < g ∨ m < k) :
    test w m p q g k = 0 := by
  have ha := Nat.mul_le_mul_right g (show 1 ≤ p from hp)
  have hb := Nat.mul_le_mul_right k (show 1 ≤ p from hp)
  rw [one_mul] at ha hb
  have ht : ¬side p q g k ≤ m := by unfold side X Y; omega
  rw [test,ite_eq_right ht]

theorem scale_shape (w : Three) (N : ℕ) {e p : ℕ} (he : 0 < e) (hp : 0 < p) (q : ℕ) :
    shape (scale w e) (N/e) p q = shape w N (e*p) (e*q) := by
  unfold shape
  rw [sum_pos_enlarge (Nat.div_le_self N e) _ (by
    intro g _ hg
    exact sum_eq_zero fun k _ => too_big _ hp (Or.inl hg))]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_pos_enlarge (Nat.div_le_self N e) _ (by
    intro k _ hk
    exact too_big _ hp (Or.inr hk))]
  exact sum_congr rfl fun k _ => scalar _ _ _ _ _ _ he

theorem scale_raw (w : Three) (N : ℕ) {e : ℕ} (he : 0 < e) :
    (scale w e).dot (raw (N/e)) =
      ∑ p ∈ pos (N/e), ∑ q ∈ pos (N/e), shape w N (e*p) (e*q) := by
  rw [raw_exact]
  exact sum_congr rfl fun p hp => sum_congr rfl fun q _ =>
    scale_shape w _ he (mem_pos.mp hp).1 q

theorem raw_small (w : Three) {m : ℕ} (hm : m < 2) : w.dot (raw m) = 0 := by
  rw [raw_exact]
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq =>
    sum_eq_zero fun g hg => sum_eq_zero fun k hk => ?_
  have ha := Nat.mul_pos (mem_pos.mp hp).1 (mem_pos.mp hg).1
  have hb := Nat.mul_pos (mem_pos.mp hq).1 (mem_pos.mp hk).1
  have ht : ¬side p q g k ≤ m := by unfold side X; omega
  rw [test,ite_eq_right ht]

#print axioms scale_raw
#print axioms raw_small
end Rectangles.Fast
