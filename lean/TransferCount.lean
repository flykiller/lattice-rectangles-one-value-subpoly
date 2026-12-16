import PathCount

namespace Rectangles.Compact
open Finset Rectangles.Subpower Carry

abbrev FourWords (r b : ℕ) :=
  (Word (r*(r*b)) × Word (r*(r*b))) × (Word (r*(r*b)) × Word (r*(r*b)))

def lineWeight (n r b : ℕ) (u : FourWords r b) : ℕ :=
  let a := u.1.1.val
  let v := u.1.2.val
  let c := u.2.1.val
  let d := u.2.2.val
  let H := 2^b
  let k := r*r
  if (flag H k a && flag H k d && columnTest r b a v c d) = true then
    transfer H k (n-1) a c 0 * transfer H k (n-1) v d 0
  else 0

def transferCount (n : ℕ) :=
  let r := chunks (bits n)
  let b := digitBits (bits n) r
  ∑ u : FourWords r b, lineWeight n r b u

theorem lineWeight_sum (n r b : ℕ) (u : FourWords r b) :
    lineWeight n r b u =
      ∑ z : Word (r*(r*b)) × Word (r*(r*b)),
        if digitTest n r b (u,z) = true then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  unfold lineWeight digitTest
  simp only [position_sum]
  split
  next h =>
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    simp only [h,Bool.true_and,Bool.and_eq_true,beq_iff_eq]
    split_ifs <;> simp_all
  next h =>
    rw [Bool.not_eq_true] at h
    simp [h]

theorem transferCount_exact {n : ℕ} (hn : 0 < n) :
    transferCount n = (Geometry.rectangles n).card := by
  rw [← digit_count_exact hn]
  let r := chunks (bits n)
  let b := digitBits (bits n) r
  let Pos := Word (r*(r*b)) × Word (r*(r*b))
  change (∑ u : FourWords r b, lineWeight n r b u) =
    ((univ : Finset (FourWords r b × Pos)).filter (fun w => digitTest n r b w = true)).card
  conv_rhs => rw [card_filter,Fintype.sum_prod_type]
  exact sum_congr rfl (fun u _ => lineWeight_sum n r b u)

#print axioms lineWeight_sum
#print axioms transferCount_exact
end Rectangles.Compact
