import Consecutive
import Exponent

/- Polynomial packets in the modular rectangle network. -/
namespace Rectangles.Compact
open Finset Rectangles.Subpower

def digit (H x i : ℕ) := x / H^i % H

lemma assemble (H x r : ℕ) :
    (∑ i ∈ range r, digit H x i * H^i) = x % H^r := by
  induction r with
  | zero => simp [Nat.mod_one]
  | succ r ih =>
    rw [sum_range_succ, ih, pow_succ, Nat.mod_mul]
    simp only [digit, mul_comm]

lemma nested_digit {H r u : ℕ} (x i : ℕ) (hu : u < r) :
    digit H (digit (H^r) x i) u = digit H x (i*r+u) := by
  have he : H^r = H^u * H^(r-u) := by rw [← pow_add, Nat.add_sub_of_le hu.le]
  have dvd : H ∣ H^(r-u) := dvd_pow_self H (by omega)
  unfold digit
  conv_lhs =>
    arg 1
    arg 1
    arg 2
    rw [he]
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd,
      Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add, Nat.mul_comm r i]

def packet (r b x u j : ℕ) :=
  ∑ i ∈ range r, digit (2^b) x (i*r+u) * j^i

def column (r b x j : ℕ) :=
  ∑ u ∈ range r, packet r b x u j * (2^b)^u

lemma mod_sum (q n : ℕ) (a b : ℕ → ℕ) (h : ∀ i < n, a i ≡ b i [MOD q]) :
    (∑ i ∈ range n, a i) ≡ ∑ i ∈ range n, b i [MOD q] := by
  induction n with
  | zero => exact Nat.ModEq.refl _
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem column_congruence {r b x j : ℕ} (hx : x < 2^(r*(r*b))) (hj : j ≤ 2^(r*b)) :
    column r b x j ≡ x [MOD 2^(r*b)-j] := by
  let H := 2^b
  have hbase : H^r = 2^(r*b) := by unfold H; rw [← pow_mul, Nat.mul_comm]
  have hb : (H^r)^r = 2^(r*(r*b)) := by rw [hbase, ← pow_mul, Nat.mul_comm (r*b)]
  have he : j ≡ H^r [MOD 2^(r*b)-j] := by
    rw [hbase]
    exact (Nat.modEq_iff_dvd' hj).mpr (dvd_refl _)
  have heq : column r b x j = ∑ i ∈ range r, digit (H^r) x i * j^i := by
    unfold column packet
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    have hi : digit (H^r) x i < H^r := Nat.mod_lt _ (by unfold H; positivity)
    calc
      _ = (∑ u ∈ range r, digit H (digit (H^r) x i) u * H^u) * j^i := by
          rw [sum_mul]
          refine sum_congr rfl (fun u hu => ?_)
          rw [nested_digit x i (mem_range.mp hu)]
          unfold H
          ring
      _ = _ := by rw [assemble, Nat.mod_eq_of_lt hi]
  rw [heq]
  have hx' := assemble (H^r) x r
  rw [Nat.mod_eq_of_lt (by rwa [hb] : x < (H^r)^r)] at hx'
  refine Nat.ModEq.trans (mod_sum _ r _ (fun i => digit (H^r) x i * (H^r)^i)
    (fun i _ => (Nat.ModEq.refl _).mul (he.pow i))) ?_
  rw [hx']

def checks (r b a v c d : ℕ) : Prop :=
  ∀ j ∈ range (2*r+1), column r b a (j+1) * column r b c (j+1) ≡
    column r b v (j+1) * column r b d (j+1) [MOD 2^(r*b)-(j+1)]

theorem checks_exact {r b f a v c d : ℕ}
    (hr : 0 < r) (hf : 2*r+1 < 2^f) (hb : 2*f+3 ≤ b)
    (ha : a < 2^(r*(r*b))) (hv : v < 2^(r*(r*b)))
    (hc : c < 2^(r*(r*b))) (hd : d < 2^(r*(r*b))) :
    checks r b a v c d ↔ a*c = v*d := by
  have hm : 2*r*f + 2*r + 1 ≤ r*b := by nlinarith
  have size {x y : ℕ} (hx : x < 2^(r*(r*b))) (hy : y < 2^(r*(r*b))) :
      x*y < 2^(2*r*(r*b)) := by
    simpa only [← pow_add, show r*(r*b)+r*(r*b)=2*r*(r*b) by ring] using
      Nat.mul_lt_mul_of_lt_of_lt hx hy
  rw [← moduli_exact hr hf hm (size ha hc) (size hv hd)]
  unfold checks
  refine forall_congr' (fun j => forall_congr' (fun hj => ?_))
  have hj' : j+1 ≤ 2^(r*b) := by
    have := Nat.le_mul_of_pos_left f (show 0 < 2*r by omega)
    exact (Nat.le_of_lt_succ (by have := mem_range.mp hj; omega : j+1 < (2^f).succ)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have L := (column_congruence ha hj').mul (column_congruence hc hj')
  have R := (column_congruence hv hj').mul (column_congruence hd hj')
  exact ⟨fun h => L.symm.trans (h.trans R), fun h => L.trans (h.trans R.symm)⟩

#print axioms column_congruence
#print axioms checks_exact
end Rectangles.Compact
