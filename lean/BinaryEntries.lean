import BinaryProbes

namespace Rectangles.Grid.Binary.Tasks
open Finset Rectangles.Compact Rectangles.Subpower
open scoped Classical
noncomputable section

/-- Each starting row has at most 16*r*w boundary bits, 8*w internal
    bits and 4*r*b digit bits. Charge the full product of these ranges. -/
def start (k : ℕ) (s : Attempt) (n : ℕ) :=
  let r := rows s n
  let b := initialBits s n
  let w := Network.width r b
  unit k n 0 * (r*2^(16*r*w+8*w+4*r*b))

lemma start_cost (k : ℕ) {n : ℕ} {s : Attempt} (h : rows s n ≤ bits n) :
    start k s n ≤ stamp (k+32) (clock n) (rowBits s n) := by
  let r := rows s n
  let b := initialBits s n
  let w := Network.width r b
  have hb : b ≤ w := Nat.le_add_right _ _
  have hw : w ≤ r*w := Nat.le_mul_of_pos_left _ (rows_pos _ _)
  have he : 4*r*b ≤ 4*(r*w) := by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hb
  apply feasible k (Nat.zero_le _) (i:=clock n+(16*r*w+8*w+4*r*b))
  · change _ ≤ 32*(clock n^5+r*w)
    rw [mul_assoc 16 r]
    have := power_bound n
    omega
  · conv_rhs => rw [pow_add]
    exact Nat.mul_le_mul_right _ (size_le h)

section
variable {N R S d : ℕ} {u : Position N R S} {g : BitGraph N} {r : Bool}
    (l : Lane u g r d) (v : BitGraph d)

/-- An entry for each actual external string assignment. Include
    initialisation and all internal assignments at that vertex. -/
def fill (k n w : ℕ) := unit k n w *
  ∑ i, entries v i * (1+Fintype.card (l.Inside i))

lemma fill_cost (k : ℕ) {n : ℕ} (w : ℕ) (hd : d ≤ bits n) :
    fill l v k n w ≤ buildCost (k+32) (clock n) l v w := by
  apply copies k (Nat.le_add_right _ _) (i:=clock n+maxPin v)
  · have := power_bound n
    omega
  · apply (sum_le_sum (s:=univ) (fun i _ =>
      Nat.mul_le_mul (entries_bound v i) (Nat.add_le_add_left
        (le_sup (s:=univ) (f:=fun i => Fintype.card (l.Inside i)) (mem_univ i)) 1))).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (size_le hd))

end

variable {m : ℕ} (b : Book m) (g v : BitGraph (2^m))

/-- Each local linear map is applied by a dense double loop. The
    permutation trials precede the selected arithmetic circuit. -/
def maps := ∑ i, entries g i * entries v i

def call (k n : ℕ) :=
  unit k n 0 * (maps g v + m.factorial + treeWork (b.library.order (2^m) v))

lemma maps_le {n : ℕ} (h : 2^m ≤ clock n) :
    maps g v ≤ 2^(clock n+(maxPin g+maxPin v)) := by
  apply (sum_le_sum (s:=univ) (fun i _ =>
    Nat.mul_le_mul (entries_bound g i) (entries_bound v i))).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,pow_add,pow_add]
  exact Nat.mul_le_mul_right _ (size_le (h.trans (tick n)))

lemma call_cost (k : ℕ) {n : ℕ} (hm : 2^m ≤ clock n) :
    call b g v k n ≤ singleCost (k+32) (clock n) b g v := by
  let w := maxPin g + maxPin v
  let I := clock n^2+w+1
  have ht := clock_pos n
  have hh : clock n ≤ clock n^2 := Nat.le_self_pow (by decide) _
  have hi : clock n^2 ≤ clock n^5 := Nat.pow_le_pow_right ht (by decide)
  apply copies k (Nat.zero_le _) (i:=I)
  · unfold I w
    omega
  · rw [mul_add,mul_one]
    exact Nat.add_le_add (pay_add (maps_le g v hm) (permutation_bound hm)
      (by unfold I w; omega) (by unfold I; omega))
      (Nat.le_mul_of_pos_left _ (by positivity))

#print axioms start_cost
#print axioms fill_cost
#print axioms call_cost
end
end Rectangles.Grid.Binary.Tasks
