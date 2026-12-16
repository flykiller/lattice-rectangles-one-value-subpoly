import GridStep
import FixedCols

/- Each packet sent by a row
   consists of the four numeral streams used by the CRT column check. -/
namespace Rectangles.Grid
open Finset Rectangles.Compact Rectangles.Compact.Network Rectangles.Compact.Boundary
open scoped Classical
noncomputable section

variable {r b : ℕ}

def rowAt (n : ℕ) (x : History (r*r)) (u : Fin r)
    (a : Fin (2*r+1) → Band (width r b)) : ℕ :=
  ∑ z : Line r b, if fromLine z u = a then Boundary.weight n x u z else 0

def checkAt (j : Fin (2*r+1)) (v : Line r (width r b)) : ℕ :=
  if testsHere (b := b) j v then 1 else 0

theorem lines_ok (n : ℕ) (x : History (r*r)) (a : Wires r b) :
    (∏ u, rowAt (b := b) n x u (bundle a u)) = rowTable n x a := by
  unfold rowAt rowTable
  rw [Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv (stripsEquiv r b)
  intro z
  change _ = ∏ u : Fin r,
    if fromLine (strips z u) u = bundle a u then Boundary.weight n x u (strips z u) else 0
  have he : (∀ u, fromLine (strips z u) u = bundle a u) ↔ send z = a := by
    simp only [funext_iff, fromLine_eq]
    exact ⟨bundles_eq _ _,fun h u j => h ▸ rfl⟩
  rw [select_prod,weight_prod]
  simp only [he]

theorem checks_ok (a : Wires r b) :
    (∏ j, checkAt (b := b) j (towers r b a j)) = tests a := by
  unfold checkAt tests
  rw [select_prod,prod_const_one]
  have h : (∀ j, testsHere (b := b) j (towers r b a j)) ↔ columns a := Iff.rfl
  simp only [h]

abbrev Vert (r : ℕ) := Fin r ⊕ Fin (2*r+1)

def visible (r b : ℕ) : Vert r → Type
  | .inl _ => Fin (2*r+1) → Band (width r b)
  | .inr _ => Line r (width r b)

def look (v : Vert r) (a : Wires r b) : visible r b v :=
  match v with
  | .inl u => bundle a u
  | .inr j => towers r b a j

def localValue (n b : ℕ) (x : History (r*r)) : (v : Vert r) → visible r b v → ℚ
  | .inl u, p => rowAt (b := b) n x u p
  | .inr j, p => checkAt (b := b) j p

def rawBoard (r b n : ℕ) (x : History (r*r)) : Tensor where
  V := Vert r
  X := Wires r b
  View := visible r b
  read := look
  table := localValue n b x

theorem raw_eval (n : ℕ) (x : History (r*r)) (a : Wires r b) :
    (rawBoard r b n x).eval a = ((rowTable n x a * tests a : ℕ):ℚ) := by
  change (∏ v : Vert r, localValue n b x v (look v a)) = _
  rw [Fintype.prod_sum_type]
  change (∏ u, (rowAt (b := b) n x u (bundle a u) : ℚ)) *
    (∏ j, (checkAt (b := b) j (towers r b a j) : ℚ)) = _
  rw [← Nat.cast_prod,← Nat.cast_prod,lines_ok,checks_ok,Nat.cast_mul]

theorem raw_sum (n b : ℕ) (hr : 0 < r) :
    (∑ x : History (r*r), (rawBoard r b n x).value) =
    ((∑ z : FourWords r b, lineWeight n r b z : ℕ):ℚ) := by
  change (∑ x : History (r*r), ∑ a : Wires r b, (rawBoard r b n x).eval a) = _
  simp only [raw_eval]
  rw [sum_comm,← network_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro a _
  rw [← Nat.cast_sum,← sum_mul,rowTable_sum _ hr]

#print axioms raw_sum
end
end Rectangles.Grid
