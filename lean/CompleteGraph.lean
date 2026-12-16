import FoldVertex
import BitGraph
import GridRectangles

namespace Rectangles.Grid.Fold
open Finset Rectangles.Compact Rectangles.Compact.Boundary Rectangles.Compact.Network
open Rectangles.Subpower
open scoped Classical
noncomputable section

def size (r b : ℕ) := 8 * width r b

abbrev Strands (r b : ℕ) := Off r × Fin (size r b)

def alphabet (r b : ℕ) : (Fin (size r b) → Bool) ≃ Inner r b :=
  Fintype.equivOfCardEq (by
    simp only [Inner,Letter,Band,Word,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_prod,← pow_add,← pow_mul]
    rw [Fintype.card_bool]
    unfold size
    congr 1
    ring)

def arrange (r b : ℕ) : (Strands r b → Bool) ≃ Outer r b where
  toFun x e := alphabet r b (fun j => x (e,j))
  invFun x e := (alphabet r b).symm (x e.1) e.2
  left_inv x := by
    funext a
    rcases a with ⟨e,j⟩
    exact congrFun ((alphabet r b).symm_apply_apply (fun k => x (e,k))) j
  right_inv x := funext fun _ => (alphabet r b).apply_symm_apply (x _)

variable {r b : ℕ} (n : ℕ) (x : History (r*r))

def complete (z : Last r b) : BitGraph r where
  E := Strands r b
  src e := e.1.val.1
  dst e := e.1.val.2
  table i p := vertex n x z (arrange r b p) i
  own i u v h := by
    apply vertex_ext n x z
    intro e he
    exact congrArg (alphabet r b) (funext fun j => h (e,j) he)

theorem complete_value (b : ℕ) :
    (rawBoard r b n x).value = ∑ z : Last r b,
      (checkAt (b:=b) (Fin.last (2*r)) z:ℚ) * (complete n x z).value := by
  rw [raw_fold]
  apply sum_congr rfl
  intro z _
  rw [BitGraph.sum_table,← (arrange r b).sum_comp (fun o => ∏ i, vertex n x z o i)]
  rfl

def fromComplete (solver : ∀ r, BitGraph r → ℚ) (n r : ℕ) :=
  let b := digitBits (bits n) r
  ∑ x : History (r*r), ∑ z : Last r b,
    (checkAt (b:=b) (Fin.last (2*r)) z:ℚ) * solver r (complete n x z)

theorem fromComplete_exact (solver : ∀ r, BitGraph r → ℚ)
    (ok : ∀ r g, solver r g = g.value) {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    fromComplete solver n r = ((Geometry.rectangles n).card:ℚ) := by
  simp only [fromComplete,ok,← complete_value]
  rw [raw_sum _ _ hr,any_size hn hr]

#print axioms complete_value
#print axioms fromComplete_exact
end
end Rectangles.Grid.Fold
