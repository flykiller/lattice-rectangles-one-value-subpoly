import OneValue
import BinaryRunCost
import BinaryCodeSize

/- Detailed bit-work allowance. Each matrix operation, table entry and
   basis test gets a polynomial factor in the input length. Crossing
   factors may take exponential work in their local bit width. -/
namespace Rectangles.Grid.Binary
open Filter Real Asymptotics Rectangles.Subpower
noncomputable section

def operations (k : ℕ) (fallback : ℕ → ℕ) (n : ℕ) :=
  let ordinary := Tasks.catalogue k n + fallback n
  let m := axes codes.search n
  if m = 0 ∨ depth codes.search n = 0 then ordinary
  else match codes.lookup (clock n) m with
    | none => ordinary
    | some b => Tasks.run k n codes.search b

theorem operations_le (k : ℕ) (base : ℕ → ℕ) (n : ℕ) :
    operations k base n ≤ charges (k+32) (fun u => Tasks.catalogue k u + base u) n := by
  unfold operations charges Codes.charged
  dsimp only
  split
  · exact le_rfl
  next h =>
    cases codes.lookup (clock n) (axes codes.search n) with
    | none => exact le_rfl
    | some b =>
      have hm : 0 < axes codes.search n := by omega
      have hd : 0 < depth codes.search n := by omega
      have hs : side codes.search n ≤ clock n := (selected codes.search (clock n) hm).2.1
      have hh : rows codes.search n^3 * clock n^2 ≤ bits n := size_fits (bits_pos n) hm hd
      have hr : rows codes.search n ≤ bits n :=
        (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
          ((Nat.le_mul_of_pos_right _ (pow_pos (clock_pos n) 2)).trans hh)
      exact Tasks.run_le _ _ _ b hs hr

variable (hp : PartitionEstimate) (ht : CubeCode.Conversion) (hs : SquareCode.RankUpper)
include hp ht hs

theorem bit_work (k : ℕ) (base : ℕ → ℕ) :
    (∀ n, 0 < n → answer n = (Geometry.rectangles n).card) ∧
    HasBound (operations k base) (9*√6/2) ∧ SubpowerTime (operations k base) :=
  ⟨fun _ h => answer_exact h, time_bound hp ht hs (k+32)
    (fun u => Tasks.catalogue k u + base u) _ (Eventually.of_forall (operations_le k base))⟩

theorem operations_below_n (k : ℕ) (base : ℕ → ℕ) :
    ∀ᶠ n in atTop, operations k base n ≤ n := by
  have hh := ((bit_work hp ht hs k base).2.2 1 one_pos).def zero_lt_one
  filter_upwards [hh] with n hn
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.rpow_one,one_mul,
    Nat.cast_le] using hn

theorem space_bound (k : ℕ) (base S : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, S n ≤ operations k base n) :
    HasBound S (9*√6/2) ∧ SubpowerTime S := by
  apply time_bound hp ht hs (k+32) (fun u => Tasks.catalogue k u + base u)
  exact hw.mono fun n h => h.trans (operations_le k base n)

#print axioms operations_le
#print axioms bit_work
#print axioms operations_below_n
#print axioms space_bound
end
end Rectangles.Grid.Binary
