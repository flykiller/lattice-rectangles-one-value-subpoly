import Labels
import Mathlib.Order.Interval.Finset.Nat

namespace Rectangles.Grid
open Finset
noncomputable section

def partCount (j : ℕ) := Fintype.card (Nat.Partition j)
def ranks (d r : ℕ) := ∑ j ∈ Icc (r-d) r, partCount j

variable {N r d j : ℕ}

theorem band_card (hr : r ≤ N) (hj : j ∈ Icc (r-d) r) :
    ((window N d r).filter (fun b => mass size b = j)).card = partCount j := by
  rw [mem_Icc] at hj
  have hn := hj.2.trans hr
  have hh (p : Nat.Partition j) :
      toBag N p ∈ (window N d r).filter (fun b => mass size b = j) := by
    rw [mem_filter,in_window hr,toBag_mass p hn]
    omega
  unfold partCount
  rw [← card_univ]
  symm
  apply card_bij (fun p _ => toBag N p)
  · exact fun p _ => hh p
  · intro p _ q _ hpq
    exact bag_injective hn hpq
  · intro b hb
    let p : Nat.Partition j :=
      ⟨toParts b,fun h => (toParts_bounds _ h).1,
        (toParts_sum b).trans (mem_filter.mp hb).2⟩
    refine ⟨p,mem_univ _,?_⟩
    funext i
    exact toParts_count b i

theorem window_card (d : ℕ) (hr : r ≤ N) : (window N d r).card = ranks d r := by
  have hm : (window N d r : Set (Bag (Fin N))).MapsTo (mass size) (Icc (r-d) r) := by
    intro b hb
    have := (in_window hr).mp hb
    exact mem_Icc.mpr ⟨by omega,this.1⟩
  rw [card_eq_sum_card_fiberwise hm,ranks]
  exact sum_congr rfl fun _ hj => band_card hr hj

theorem ranks_pos (d r : ℕ) : 0 < ranks d r := by
  have he : r ∈ Icc (r-d) r := mem_Icc.mpr ⟨Nat.sub_le _ _,le_rfl⟩
  exact lt_of_lt_of_le (show 0 < partCount r from Fintype.card_pos)
    (single_le_sum (f := partCount) (fun _ _ => Nat.zero_le _) he)

#print axioms window_card
end
end Rectangles.Grid
