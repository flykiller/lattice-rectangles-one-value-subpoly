import Carry

namespace Rectangles.Compact
open Finset Rectangles.Subpower Carry

/-- Mathematical parameter selection by a finite search. -/
def chunks (B : ℕ) :=
  let t := Nat.log 2 B + 1
  max 1 ((List.range (B+1)).foldl (fun x y => if y^3 ≤ B/(t*t) then y else x) 0)

def sampleBits (r : ℕ) := Nat.log 2 (2*r+1)+1

def digitBits (B r : ℕ) :=
  max (2*sampleBits r+3) ((B+r*r-1)/(r*r))

lemma sample_fits (r : ℕ) : 2*r+1 < 2^sampleBits r :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

lemma chosen_width (B : ℕ) {r : ℕ} (hr : 0 < r) :
    2*sampleBits r+3 ≤ digitBits B r ∧ B ≤ r*(r*digitBits B r) := by
  have hh : 0 < r*r := Nat.mul_pos hr hr
  have h : (B+r*r-1)/(r*r) ≤ digitBits B r := le_max_right _ _
  rw [Nat.div_le_iff_le_mul hh,Nat.mul_comm (digitBits B r)] at h
  rw [← Nat.mul_assoc]
  exact ⟨le_max_left _ _,by omega⟩

lemma digit_span (b r : ℕ) : (2^b:ℕ)^(r*r) = 2^(r*(r*b)) := by
  rw [← pow_mul,show b*(r*r) = r*(r*b) by ring]

def digitTest {B : ℕ} (n r b : ℕ) (w : Data B) : Bool :=
  let a := w.1.1.1.val
  let v := w.1.1.2.val
  let c := w.1.2.1.val
  let d := w.1.2.2.val
  let H := 2^b
  let k := r*r
  flag H k a && flag H k d && columnTest r b a v c d &&
    (run H k (n-1) a c w.2.1.val 0 == 0) && (run H k (n-1) v d w.2.2.val 0 == 0)

theorem digitTest_iff {n r b B : ℕ} (hn : 0 < n) (hn' : n ≤ 2^B)
    (hr : 0 < r) (hb : 2*sampleBits r+3 ≤ b) (hB : B ≤ r*(r*b)) (w : Data B) :
    digitTest n r b w = true ↔ check n w := by
  have hp : (0:ℕ) < 2^b := by positivity
  have hwidth : 2^B ≤ (2^b:ℕ)^(r*r) := by
    rw [digit_span]; exact Nat.pow_le_pow_right (by decide) hB
  have hf (x : Word B) := x.isLt.trans_le hwidth
  have hN : n-1 < (2^b:ℕ)^(r*r) := lt_of_lt_of_le (by omega : n-1 < 2^B) hwidth
  rw [← compactCheck_iff hr (sample_fits r) hb hB]
  simp only [digitTest,Bool.and_eq_true,beq_iff_eq,
    flag_correct hp (hf w.1.1.1),flag_correct hp (hf w.1.2.2),test_correct,
    terminal hp hN (hf w.1.1.1) (hf w.1.2.1) (hf w.2.1),
    terminal hp hN (hf w.1.1.2) (hf w.1.2.2) (hf w.2.2),compactCheck,and_assoc]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  omega

def padded (n : ℕ) :=
  let r := chunks (bits n)
  r*(r*digitBits (bits n) r)

noncomputable def digitCount (n : ℕ) :=
  let r := chunks (bits n)
  let b := digitBits (bits n) r
  ((univ : Finset (Data (padded n))).filter fun w => digitTest n r b w = true).card

/-- The selected parameters, padded words, flags, carries and modular checks
    give the geometric count without any user-supplied size conditions. -/
theorem digit_count_exact {n : ℕ} (hn : 0 < n) :
    digitCount n = (Geometry.rectangles n).card := by
  let r := chunks (bits n)
  let b := digitBits (bits n) r
  have hr : 0 < r := lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _)
  obtain ⟨hb,hB⟩ := chosen_width (bits n) hr
  have hfit : n ≤ 2^padded n := (inputFits n).trans (Nat.pow_le_pow_right (by decide) hB)
  rw [← exact_count n hfit]
  change ((univ : Finset (Data (padded n))).filter fun w => digitTest n r b w = true).card = _
  unfold solutions
  congr 1
  ext w
  simp only [mem_filter,mem_univ,true_and]
  exact digitTest_iff hn hfit hr hb (le_refl (padded n)) w

theorem digit_count_recover {n : ℕ} (hn : 0 < n) :
    digitCount n % 2^(6*bits n+1) = (Geometry.rectangles n).card := by
  rw [digit_count_exact hn]
  exact Nat.mod_eq_of_lt ((exact_bound n (inputFits n)).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))

#print axioms digitTest_iff
#print axioms digit_count_exact
#print axioms digit_count_recover
end Rectangles.Compact
