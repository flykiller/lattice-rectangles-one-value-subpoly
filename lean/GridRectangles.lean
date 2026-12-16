import RawBoard

namespace Rectangles.Grid
open Finset Rectangles.Compact Rectangles.Compact.Boundary Rectangles.Subpower
noncomputable section

theorem any_size {n : ℕ} (hn : 0 < n) {r : ℕ} (hr : 0 < r) :
    let b := digitBits (bits n) r
    (∑ z : FourWords r b, lineWeight n r b z) = (Geometry.rectangles n).card := by
  let b := digitBits (bits n) r
  let N := r*(r*b)
  have he := chosen_width (bits n) hr
  have hn' : n ≤ 2^N := (inputFits n).trans (Nat.pow_le_pow_right (by decide) he.2)
  rw [← exact_count n hn']
  let P := Word N × Word N
  have hh : ((univ : Finset (FourWords r b × P)).filter
      (fun z => digitTest n r b z = true)).card = (solutions n N).card := by
    unfold solutions
    congr 1
    ext z
    simp only [mem_filter,mem_univ,true_and]
    exact digitTest_iff hn hn' hr he.1 (le_refl N) z
  rw [← hh]
  dsimp only
  conv_rhs => rw [card_filter,Fintype.sum_prod_type]
  exact sum_congr rfl fun z _ => lineWeight_sum n r b z

#print axioms any_size
end
end Rectangles.Grid
