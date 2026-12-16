import BinaryEntries

namespace Rectangles.Grid.Binary.Tasks
open Finset Rectangles.Subpower
open scoped Classical
noncomputable section

variable {m : ℕ} (k n : ℕ) (b : Book m)

def finish (g : BitGraph (2^m)) :=
  if hg : Loopless g then
    let f := b.calls g hg
    unit k n (maxPin g) + ∑ a : f.I, call b g (f.graph a) k n
  else 2 ^ Fintype.card g.E

def grid (j : ℕ) (g : BitGraph ((2^m)^j)) : ℕ :=
  if he : j=1 then finish k n b ((by rw [he,pow_one] : (2^m)^j=2^m) ▸ g)
  else if j=0 then 2 ^ Fintype.card g.E
  else
    let u := layout g (factor (2^m) j)
    let w := surrounding (2^m) j g
    unit k n w + ∑ a : Sheets (2^m) j g,
      if prefersRow (2^m) j g a then
        let v := rowChild (2^m) j g a
        fill (alongRows u g) v k n w + grid (j/2) v
      else
        let v := colChild (2^m) j g a
        fill (alongCols u g) v k n w + grid (j-j/2) v
termination_by j
decreasing_by all_goals omega

lemma finish_le (hm : 2^m ≤ clock n) (g : BitGraph (2^m)) :
    finish k n b g ≤ terminalCost (k+32) (clock n) b g := by
  rw [finish,terminalCost]
  split
  · exact Nat.add_le_add (one_unit _ _ _)
      (sum_le_sum fun _ _ => call_cost b g _ k hm)
  · exact le_rfl

theorem grid_le (hm : 2^m ≤ clock n) :
    ∀ j (g : BitGraph ((2^m)^j)), (2^m)^j ≤ bits n →
      grid k n b j g ≤ gridCost (k+32) (clock n) b j g := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro g h
    erw [grid.eq_1,gridCost.eq_1]
    by_cases hj : j=1
    · subst j
      rw [dite_eq_left rfl,dite_eq_left rfl]
      exact finish_le k n b hm _
    rw [dite_eq_right hj,dite_eq_right hj]
    by_cases hz : j=0
    · rw [ite_eq_left hz,ite_eq_left hz]
    rw [ite_eq_right hz,ite_eq_right hz]
    dsimp only
    apply Nat.add_le_add (one_unit _ _ _)
    apply sum_le_sum
    intro a _
    split
    · have h' := (Nat.pow_le_pow_right (by positivity : 0 < 2^m)
        (show j/2 ≤ j by omega)).trans h
      exact Nat.add_le_add (fill_cost _ _ k _ h') (ih _ (by omega) _ h')
    · have h' := (Nat.pow_le_pow_right (by positivity : 0 < 2^m)
        (Nat.sub_le j (j/2))).trans h
      exact Nat.add_le_add (fill_cost _ _ k _ h') (ih _ (by omega) _ h')

def run (s : Attempt) (book : Book (axes s n)) :=
  catalogue k n + ∑ x : HistoryAt s n, ∑ z : LastAt s n,
    (start k s n + grid k n book (depth s n) (Fold.complete n x z))

theorem run_le (s : Attempt) (book : Book (axes s n)) (hm : side s n ≤ clock n)
    (hr : rows s n ≤ bits n) : run k n s book ≤ work (k+32) s n book := by
  apply Nat.add_le_add (catalogue_cost _ _)
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    Nat.add_le_add (start_cost k hr) (grid_le k n book hm _ _ hr)

#print axioms finish_le
#print axioms grid_le
#print axioms run_le
end
end Rectangles.Grid.Binary.Tasks
