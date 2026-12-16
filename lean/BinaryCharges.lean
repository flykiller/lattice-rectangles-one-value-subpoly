import BinaryWork
import BinaryInside

/- A compositional cost bound. The parameter p can be any fixed
   natural number. Taking it sufficiently large charges polynomial
   bit costs, the bounded search and local table construction.
   The counts of pages, internal assignments, calls and scalar work
   depend on the particular graphs of the evaluator. -/
namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

def fee (p t w : ℕ) := p * (1+t^p+w)
def stamp (p t w : ℕ) := 2 ^ fee p t w

lemma fee_mono (p t : ℕ) {w v : ℕ} (h : w ≤ v) : fee p t w ≤ fee p t v :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)

variable {m : ℕ} (p t : ℕ) (b : Book m)

def singleCost (g v : BitGraph (2^m)) :=
  stamp p t (maxPin g+maxPin v) * (1+treeWork (b.library.order (2^m) v))

def terminalCost (g : BitGraph (2^m)) :=
  if hg : Loopless g then
    let f := b.calls g hg
    stamp p t (maxPin g) + ∑ a : f.I, singleCost p t b g (f.graph a)
  else 2 ^ Fintype.card g.E

def insideMax {n R S k : ℕ} {u : Position n R S}
    {g : BitGraph n} {r : Bool} (l : Lane u g r k) :=
  univ.sup fun i => Fintype.card (l.Inside i)

def buildCost {n R S k : ℕ} {u : Position n R S} {g : BitGraph n} {r : Bool}
    (l : Lane u g r k) (v : BitGraph k) (w : ℕ) :=
  stamp p t (w+maxPin v) * (1+insideMax l)

def gridCost (j : ℕ) (g : BitGraph ((2^m)^j)) : ℕ :=
  if he : j=1 then terminalCost p t b ((by rw [he,pow_one] : (2^m)^j=2^m) ▸ g)
  else if j=0 then 2 ^ Fintype.card g.E
  else
    let u := layout g (factor (2^m) j)
    let w := surrounding (2^m) j g
    stamp p t w + ∑ a : Sheets (2^m) j g,
      if prefersRow (2^m) j g a then
        let v := rowChild (2^m) j g a
        buildCost p t (alongRows u g) v w + gridCost (j/2) v
      else
        let v := colChild (2^m) j g a
        buildCost p t (alongCols u g) v w + gridCost (j-j/2) v
termination_by j
decreasing_by all_goals omega

def work (p : ℕ) (s : Attempt) (n : ℕ) (b : Book (axes s n)) :=
  stamp p (clock n) 0 +
    ∑ x : HistoryAt s n, ∑ z : LastAt s n,
      (stamp p (clock n) (rowBits s n) +
        gridCost p (clock n) b (depth s n) (Fold.complete n x z))

def coreBits (p : ℕ) (s : Attempt) (H : ℝ) (n : ℕ) :=
  fee p (clock n) (2*localBits s n) + (3*localBits s n+2) +
    (treeBits s H n+copyBits s n)

def totalBits (p : ℕ) (s : Attempt) (H : ℝ) (n : ℕ) :=
  coreBits p s H n + (nodeBits s n+clock n) + outerBits s n +
    fee p (clock n) (rowBits s n) + 2

lemma inside_cap {n R S k : ℕ} {u : Position n R S} {g : BitGraph n} {r : Bool}
    (l : Lane u g r k) (hg : Loopless g) (ha : attached l l.start ∧ attached l l.finish)
    {w : ℕ} (hw : ∀ i, volume g (cluster l.group i) ≤ w) :
    insideMax l ≤ 2^(3*w) := by
  apply Finset.sup_le
  intro i _
  exact (internal_choices hg l ha i).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (hw i)))

lemma row_cap {K j : ℕ} (g : BitGraph (K^j)) (hg : Loopless g) (hj : 1 < j) :
    insideMax (alongRows (layout g (factor K j)) g) ≤ 2^(3*surrounding K j g) := by
  apply inside_cap _ hg (row_attached _ _)
  intro i
  rw [surrounding,groups,ite_eq_left hj]
  dsimp only
  exact le_max_of_le_right (le_max_of_le_left (Finset.le_sup
    (f:=fun a => volume g (cluster (layout g (factor K j)).rows a)) (mem_univ i)))

lemma col_cap {K j : ℕ} (g : BitGraph (K^j)) (hg : Loopless g) (hj : 1 < j) :
    insideMax (alongCols (layout g (factor K j)) g) ≤ 2^(3*surrounding K j g) := by
  apply inside_cap _ hg (col_attached _ _)
  intro i
  rw [surrounding,groups,ite_eq_left hj]
  dsimp only
  exact le_max_of_le_right (le_max_of_le_right (Finset.le_sup
    (f:=fun a => volume g (cluster (layout g (factor K j)).cols a)) (mem_univ i)))

#print axioms work
#print axioms row_cap
#print axioms col_cap
end
end Rectangles.Grid.Binary
