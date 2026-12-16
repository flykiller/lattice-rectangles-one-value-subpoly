import BinaryGrid
import FastExact
import Mathlib.Order.Filter.AtTopBot.Basic

namespace Rectangles.Grid.Binary
open Filter Rectangles.Subpower
noncomputable section

def digits (t : ℕ) := Nat.log 2 t + 1
def clock (n : ℕ) := digits (bits n)
def levelsOf (t m : ℕ) := (t-1-2*digits t)/(3*m)

theorem levels_bounds {t m : ℕ} (hm : 0 < m) :
    t < 3*m*levelsOf t m + 3*m + 1 + 2*digits t ∧
    (0 < levelsOf t m → 3*m*levelsOf t m + 1 + 2*digits t ≤ t) := by
  have he := Nat.mod_add_div (t-1-2*digits t) (3*m)
  have hl := Nat.mod_lt (t-1-2*digits t) (show 0 < 3*m by omega)
  change _ + 3*m*levelsOf t m = _ at he
  constructor
  · omega
  · intro hd
    have : 0 < 3*m*levelsOf t m := by positivity
    omega

theorem size_fits {B m : ℕ} (hB : 0 < B) (hm : 0 < m)
    (hd : 0 < levelsOf (digits B) m) :
    let t := digits B
    ((2^m)^(levelsOf t m))^3 * t^2 ≤ B := by
  let t := digits B
  have ht : t ≤ 2^digits t := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  have he : m * levelsOf t m * 3 + digits t * 2 ≤ Nat.log 2 B := by
    have h := (levels_bounds (t:=t) hm).2 hd
    rw [show 3*m*levelsOf t m = m*levelsOf t m*3 by ring] at h
    change _ + 1 + _ ≤ Nat.log 2 B + 1 at h
    omega
  dsimp only
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)).trans
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← Nat.mul_assoc]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans (Nat.pow_log_le_self _ hB.ne')

/-- A bounded search reports a library or failure. The table identities
    are checked separately by the evaluator. Completeness affects cost. -/
abbrev Attempt := ℕ → ℕ → Option Library
def succeeds (search : Attempt) (t m : ℕ) : Prop :=
  0 < m ∧ 2^m ≤ t ∧ (search t m).isSome = true
open scoped Classical in
def choose (search : Attempt) (t : ℕ) :=
  Nat.findGreatest (succeeds search t) (digits t)

theorem selected (search : Attempt) (t : ℕ) (h : 0 < choose search t) :
    succeeds search t (choose search t) := by
  classical
  exact (Nat.findGreatest_eq_iff.mp
    (show Nat.findGreatest (succeeds search t) (digits t) = choose search t from rfl)).2.1 h.ne'

theorem selected_ge (search : Attempt) {t m : ℕ} (h : succeeds search t m) :
    m ≤ choose search t := by
  classical
  exact Nat.le_findGreatest ((Nat.le_log_of_pow_le (by decide : 1 < 2) h.2.1).trans
    (Nat.le_succ _)) h

def axes (search : Attempt) (n : ℕ) := choose search (clock n)
def depth (search : Attempt) (n : ℕ) := levelsOf (clock n) (axes search n)

def program (search : Attempt) (n : ℕ) : ℕ :=
  let m := axes search n
  let d := depth search n
  if m = 0 ∨ d = 0 then Rectangles.Fast.count n
  else match search (clock n) m with
    | none => Rectangles.Fast.count n
    | some lib => count lib m d n

theorem program_exact (search : Attempt) {n : ℕ} (hn : 0 < n) :
    program search n = (Geometry.rectangles n).card := by
  unfold program
  dsimp only
  split
  · exact Rectangles.Fast.count_exact hn
  · split
    · exact Rectangles.Fast.count_exact hn
    · exact count_exact _ _ _ hn

def Complete (search : Attempt) : Prop :=
  ∀ m, 0 < m → ∀ᶠ t in atTop, (search t m).isSome = true

theorem digits_top : Tendsto digits atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (2^k)] with t ht
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) ht).trans (Nat.le_succ _)

theorem bits_top : Tendsto bits atTop atTop := by
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  exact digits_top.comp he

theorem clock_top : Tendsto clock atTop atTop := digits_top.comp bits_top

theorem axes_top {search : Attempt} (ha : Complete search) :
    Tendsto (axes search) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [clock_top.eventually (ha (k+1) (Nat.succ_pos _)),
    clock_top.eventually (eventually_ge_atTop (2^(k+1)))] with n hp hq
  exact (Nat.le_succ k).trans (selected_ge search ⟨Nat.succ_pos _,hq,hp⟩)

#print axioms size_fits
#print axioms selected
#print axioms selected_ge
#print axioms program_exact
#print axioms axes_top
end
end Rectangles.Grid.Binary
