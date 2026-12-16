import CompleteGraph
import ChildBits
import Widths
import Library

/- Every grid is in row-major order. Each nonempty pair of diagonals
   uses exactly one crossing. Compare the scaled energies, including
   in the small cases, by cross multiplication. -/
namespace Rectangles.Grid.Binary
open Finset Rectangles.Subpower
open scoped Classical
noncomputable section

def layout {n R S : ℕ} (g : BitGraph n) (h : n = R*S) : Position n R S :=
  ⟨(finCongr h).trans finProdFinEquiv.symm, Fintype.card g.E + 1, Nat.succ_pos _⟩

section
variable {n R S : ℕ} (g : BitGraph n) (h : n = R*S)

theorem one_piece (t : CellTag R S) :
    ((layout g h).slices g).pieces t ≤ 1 := by
  let w := (layout g h).slices g
  have hw (s : Bool) : w.length t s ≤ Fintype.card g.E :=
    Fintype.card_subtype_le _
  have hc : w.cap = Fintype.card g.E + 1 := rfl
  change w.pieces t ≤ 1
  unfold Slices.pieces
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul w.pos]
  have := hw true
  have := hw false
  omega

theorem whole (t : CellTag R S) (s : Bool) (i : Fin (((layout g h).slices g).pieces t)) :
    ((layout g h).slices g).width ⟨t,i⟩ s = ((layout g h).slices g).length t s := by
  have hp := one_piece g h t
  have hi := i.isLt
  have he : ((layout g h).slices g).pieces t = 1 := by omega
  have hz : i.val = 0 := by omega
  simp [Slices.width,sliceWidth,he,hz]

def takeRows (a b : ℕ) (x : BitGraph R) (y : BitGraph S) : Prop :=
  b * R^2 * x.energy ≤ a * S^2 * y.energy

def branch (a b : ℕ) (row : BitGraph R → ℚ) (col : BitGraph S → ℚ)
    (page : ((layout g h).spread g).d.Pages) : ℚ :=
  let x := (alongRows (layout g h) g).merged page
  let y := (alongCols (layout g h) g).merged page
  if takeRows a b x y then row x else col y

def step (a b : ℕ) (row : BitGraph R → ℚ) (col : BitGraph S → ℚ) : ℚ :=
  (∑ p, branch g h a b row col p) / ((layout g h).spread g).d.scale

theorem step_exact (a b : ℕ) (row : BitGraph R → ℚ) (col : BitGraph S → ℚ)
    (hr : ∀ x, row x = x.value) (hc : ∀ y, col y = y.value) :
    step g h a b row col = g.value := by
  simp only [step,branch,hr,hc,Lane.merged_value,ite_self]
  rw [((layout g h).spread g).unroll,mul_comm,
      mul_div_cancel_right₀ _ ((layout g h).spread g).d.positive.ne']
end

theorem factor (K j : ℕ) : K^j = K^(j/2)*K^(j-j/2) := by
  rw [← pow_add,show j/2+(j-j/2)=j by omega]

theorem halves {j : ℕ} (hj : 1 < j) :
    0 < j/2 ∧ j/2 ≤ j-j/2 ∧ j-j/2 < j ∧ j ≤ 3*(j/2) ∧ 3*(j-j/2) ≤ 2*j := by
  omega

def solve (lib : Library) (K j : ℕ) (g : BitGraph (K^j)) : ℚ :=
  if _hj : j ≤ 1 then lib.apply _ g
  else step g (factor K j) (j/2) (j-j/2)
    (fun x => solve lib K (j/2) x)
    (fun y => solve lib K (j-j/2) y)
termination_by j
decreasing_by all_goals omega

theorem solve_exact (lib : Library) (K j : ℕ) (g : BitGraph (K^j)) :
    solve lib K j g = g.value := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [solve]
    split
    · exact lib.apply_ok _ g
    · exact step_exact _ _ _ _ _ _ (ih _ (by omega)) (ih _ (by omega))

def atSize (lib : Library) (m d n : ℕ) (g : BitGraph n) : ℚ :=
  if h : n=(2^m)^d then solve lib (2^m) d (h ▸ g) else lib.apply n g

theorem atSize_exact (lib : Library) (m d n : ℕ) (g : BitGraph n) :
    atSize lib m d n g = g.value := by
  by_cases h : n=(2^m)^d
  · subst n
    simp [atSize,solve_exact]
  · simp [atSize,h,Library.apply_ok]

def count (lib : Library) (m d n : ℕ) : ℕ :=
  (Fold.fromComplete (atSize lib m d) n ((2^m)^d)).num.toNat

theorem count_exact (lib : Library) (m d : ℕ) {n : ℕ} (hn : 0 < n) :
    count lib m d n = (Geometry.rectangles n).card := by
  simp only [count,Fold.fromComplete_exact _ (atSize_exact _ _ _) hn
    (pow_pos (pow_pos (by decide : 0 < 2) m) _)]
  simp

#print axioms one_piece
#print axioms whole
#print axioms step_exact
#print axioms solve_exact
#print axioms count_exact
end
end Rectangles.Grid.Binary
