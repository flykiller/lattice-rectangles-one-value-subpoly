import BinaryConclusion

/- A more detailed account of the local work. A unit of work may cost
   a fixed polynomial in the input length. A crossing of width w may
   additionally cost 2^(k*w) such units. -/
namespace Rectangles.Grid.Binary.Tasks
open Filter Finset Rectangles.Subpower
open scoped Classical
noncomputable section

def unit (k n w : ℕ) := (bits n+1)^k * 2^(k*w)

lemma input (n : ℕ) : bits n + 1 ≤ 2^clock n :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) (bits n)

lemma tick (n : ℕ) : clock n ≤ bits n := digits_le (bits_pos n)

lemma power_bound (n : ℕ) : clock n ≤ clock n^5 :=
  Nat.le_self_pow (by decide) _

lemma feasible {n w v i x : ℕ} (k : ℕ) (hw : v ≤ w)
    (hi : i ≤ 32*((clock n)^5+w)) (hx : x ≤ 2^i) :
    unit k n v * x ≤ stamp (k+32) (clock n) w := by
  have ht := clock_pos n
  have hd : clock n^5 ≤ clock n^(k+32) := Nat.pow_le_pow_right ht (by omega)
  rw [unit,stamp,fee]
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (input n) k)) hx).trans
  rw [← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have he : clock n+v ≤ 1+clock n^(k+32)+w := by have := power_bound n; omega
  nlinarith only [Nat.mul_le_mul_left k he,hi,hd]

lemma one_unit (k n w : ℕ) : unit k n w ≤ stamp (k+32) (clock n) w := by
  simpa only [mul_one] using
    feasible (n:=n) (x:=1) (i:=0) k (le_refl w) (Nat.zero_le _) (by simp)

lemma copies (k : ℕ) {n v w x count : ℕ} (hw : v ≤ w)
    {i : ℕ} (hi : i ≤ 32*(clock n^5+w)) (hx : x ≤ 2^i * count) :
    unit k n v * x ≤ stamp (k+32) (clock n) w * count := by
  apply (Nat.mul_le_mul_left _ hx).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (feasible k hw hi le_rfl)

variable {N : ℕ}

def entries (g : BitGraph N) (i : Fin N) := Fintype.card (g.wires.View i)

lemma entries_bound (g : BitGraph N) (i : Fin N) :
    entries g i ≤ 2^maxPin g := by
  change Fintype.card (g.wires.Pin i → Bool) ≤ _
  rw [Fintype.card_fun,Fintype.card_bool]
  exact Nat.pow_le_pow_right (by decide) (le_sup (f:=pins g) (mem_univ i))

lemma size_le {n : ℕ} (h : N ≤ bits n) : N ≤ 2^clock n :=
  h.trans ((Nat.le_succ _).trans (input n))

#print axioms feasible
#print axioms entries_bound
end
end Rectangles.Grid.Binary.Tasks
