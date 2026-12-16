import BinaryMetric

namespace Rectangles.Grid.Binary
open Finset
noncomputable section

def ceilQuot (a b : ℕ) := (a+b-1)/b
def entry (P B x : ℕ) := ceilQuot (P*x) B
def copies (P B h : ℕ) := ceilQuot B (h*P)
def padded (P B h x : ℕ) := copies P B h * h * entry P B x

lemma round_spec {a b : ℕ} (hb : 0 < b) :
    a ≤ ceilQuot a b * b ∧ ceilQuot a b * b < a+b := by
  have he := Nat.mod_add_div (a+b-1) b
  rw [Nat.mul_comm b] at he
  have hl := Nat.mod_lt (a+b-1) hb
  unfold ceilQuot
  omega

variable {P B h x : ℕ}

lemma entry_bound (hB : 0 < B) (hx : x ≤ B) : entry P B x ≤ P := by
  have hh := (round_spec (a:=P*x) hB).2
  by_contra! h
  have ht := Nat.mul_le_mul_right B (show P+1 ≤ ceilQuot (P*x) B from h)
  rw [Nat.add_mul,one_mul] at ht
  have := Nat.mul_le_mul_left P hx
  omega

lemma entry_attained (hB : 0 < B) (P : ℕ) : entry P B B = P := by
  refine le_antisymm (entry_bound hB le_rfl) ?_
  exact (Nat.le_of_mul_le_mul_right (round_spec (a:=P*B) hB).1 hB)

theorem padded_bounds (hB : 0 < B) (hh : 0 < h) (hp : 0 < P) (hx : x ≤ B) :
    x ≤ padded P B h x ∧ P*padded P B h x ≤ P*x+B+h*P^2 := by
  have hr := round_spec (a:=P*x) hB
  have hn := round_spec (a:=B) (show 0 < h*P by positivity)
  have he := entry_bound (P:=P) hB hx
  change P*x ≤ entry P B x*B ∧ entry P B x*B < P*x+B at hr
  change B ≤ copies P B h*(h*P) ∧ copies P B h*(h*P) < B+h*P at hn
  have ha : P*padded P B h x = entry P B x * (copies P B h*(h*P)) := by
    unfold padded
    ring
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [ha]
    exact hr.1.trans (Nat.mul_le_mul_left _ hn.1)
  · rw [ha]
    calc
      _ ≤ entry P B x * (B+h*P) := Nat.mul_le_mul_left _ hn.2.le
      _ = entry P B x * B + entry P B x * (h*P) := Nat.mul_add _ _ _
      _ ≤ P*x+B+P*(h*P) := Nat.add_le_add hr.2.le (Nat.mul_le_mul_right _ he)
      _ = _ := by ring

theorem copies_bound (hB : 0 < B) (hh : 0 < h) (hp : 0 < P) :
    0 < copies P B h ∧ copies P B h * h * P ≤ B+h*P := by
  have hn := round_spec (a:=B) (show 0 < h*P by positivity)
  constructor
  · by_contra! hzero
    have hz : ceilQuot B (h*P) = 0 := Nat.eq_zero_of_le_zero hzero
    rw [hz,zero_mul] at hn
    omega
  · rw [Nat.mul_assoc]
    exact hn.2.le

lemma pad_error {K : ℕ} (hB : 0 < B) (hh : 0 < h) (hk : 0 < K) (hx : x ≤ B) :
    (padded (K^2) B h x : ℝ) ≤ (x:ℝ) + ((B:ℝ)/K^2 + h*K^2) := by
  have ha := (padded_bounds hB hh (pow_pos hk 2) hx).2
  have he : (K:ℝ)^2 * padded (K^2) B h x ≤ (K:ℝ)^2*x + B + h*((K:ℝ)^2)^2 :=
    by exact_mod_cast ha
  have hk' : (0:ℝ) < K := by positivity
  field_simp
  linarith only [he]

lemma young {x y z K : ℝ} (hk : 0 < K) (hz : 0 ≤ z) (hu : z ≤ x+y) :
    z^2 ≤ (1+1/K)*x^2 + (1+K)*y^2 := by
  have hs := pow_le_pow_left₀ hz hu 2
  apply hs.trans
  field_simp
  nlinarith only [sq_nonneg (x-K*y)]

#print axioms entry_bound
#print axioms entry_attained
#print axioms padded_bounds
#print axioms copies_bound
#print axioms pad_error
end
end Rectangles.Grid.Binary
