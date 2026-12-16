import BinaryReader

namespace Rectangles.Grid.Binary.CubeCode
open Finset
open scoped Classical
noncomputable section

def axial {m : ℕ} (e : Pair (2^m)) : Prop :=
  ∃ i : Fin m, ∀ j, positions m e.val.1 j ≠ positions m e.val.2 j ↔ j=i

abbrev Link (m : ℕ) := {e : Pair (2^m) // axial e}
abbrev Lengths (m : ℕ) := Link m → ℕ
abbrev Demand (m : ℕ) := Pair (2^m) → ℕ

variable {m : ℕ}

def cube (w : Lengths m) : Wiring (2^m) where
  E := Σ e, Fin (w e)
  src k := k.1.val.val.1
  dst k := k.1.val.val.2

def axis (w : Lengths m) (k : (cube w).E) : Fin m := k.1.property.choose

lemma direction (w : Lengths m) (k : (cube w).E) (j : Fin m) :
    positions m ((cube w).src k) j ≠ positions m ((cube w).dst k) j ↔ j = axis w k :=
  k.1.property.choose_spec j

lemma width (w : Lengths m) (i : Pair (2^m)) :
    widths (cube w) i = ∑ e : Link m, if e.val = i then w e else 0 := by
  change (∑ k : Σ e, Fin (w e),
    if joins k.1.val.val.1 k.1.val.val.2 i.val.1 i.val.2 then 1 else 0) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  by_cases h : e.val = i
  · simp [h]
  · have hh := mt (joins_pair (p:=e.val) (q:=i)).mp h
    simp [hh,h]

lemma energy (w : Lengths m) : norm2 (widths (cube w)) = norm2 w := by
  unfold norm2
  symm
  apply Fintype.sum_of_injective (fun e : Link m => e.val) Subtype.val_injective
  · intro i hi
    have hh (e : Link m) : e.val ≠ i := fun h => hi ⟨e,h⟩
    simp [width,hh]
  · intro e
    rw [width]
    simp [Subtype.val_inj]

abbrev Addr (b : Demand m) (w : Lengths m) :=
  Σ i, (lines b).View i × (cube w).View i

abbrev Page (b : Demand m) (R : Type) := Σ w : Lengths m, Addr b w → R
abbrev Data (b : Demand m) (r : ℕ) (R : Type) := Fin r → Page b R

def identity {b : Demand m} {r : ℕ} {R : Type}
    (scale : ℚ) (v : Data b r R) (toQ : R → ℚ) : Transfer (lines b) where
  A := Fin r
  supply a := cube (v a).1
  scale := scale
  mat a i x y := toQ ((v a).2 ⟨i,x,y⟩)

#print axioms direction
#print axioms energy
end
end Rectangles.Grid.Binary.CubeCode
