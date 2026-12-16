import BinaryReader

namespace Rectangles.Grid.Binary.SquareCode
open Finset
noncomputable section

abbrev Cell (h : ℕ) := Fin (2^h) × Fin (2^h)
abbrev Data (h r : ℕ) (R : Type) :=
  Fin r → (Cell h → R) × (Cell h → R) × (Cell h → R)

def fields (h r : ℕ) : Codec (Data h r ℤ) :=
  let v := Codec.table (Cell h) Codec.integer
  (v.pair (v.pair v)).vector r

variable {h r : ℕ}

/-- The basis test is exactly the one for two elementary matrices. -/
def Basis {R : Type} [CommRing R] (scale : R) (v : Data h r R) :=
  ∀ a b i j s k,
    ∑ t, (v t).1 (i,j) * (v t).2.1 (s,k) * (v t).2.2 (a,b) =
      if k=b then (if s=j then (if i=a then scale else 0) else 0) else 0

abbrev Raw := File (fun h r => Data h r ℤ)

structure Good (m : ℕ) (x : Raw) : Prop where
  positive : 0 < x.step
  scale : 0 < x.scale
  low : 2^(2*x.step) ≤ x.terms
  high : x.terms^(4*m) ≤ 2^(x.step*(9*m+4))
  basis : Basis (x.scale:ℤ) x.data

def block (m : ℕ) (x : Raw) (g : Good m x) :
    Fast.SquareBlock m where
  b := {
    I := Fin (2^x.step)
    J := Fin (2^x.step)
    K := Fin (2^x.step)
    R := Fin x.terms
    scale := x.scale
    positive := by exact_mod_cast g.scale
    left := fun t i j => (x.data t).1 (i,j)
    right := fun t s k => (x.data t).2.1 (s,k)
    out := fun t a b => (x.data t).2.2 (a,b)
    basis := g.basis }
  h := x.step
  positive := g.positive
  left := Fintype.card_fin _
  middle := Fintype.card_fin _
  right := Fintype.card_fin _
  low := by simpa using g.low
  high := by simpa using g.high

def decode (m : ℕ) := File.check fields (Good m) (block m)

theorem bounds {m k : ℕ} {b : Fast.SquareBlock m} (hd : decode m k = some b) :
    b.h < Nat.log 2 k ∧ b.rank < Nat.log 2 k := by
  obtain ⟨x,g,rfl,h1,_,h2⟩ := File.reads fields _ (block m) hd
  exact ⟨h1,(Fintype.card_fin x.terms).trans_lt h2⟩

def append (v : Data h r ℚ) (d : ℕ) : Data h (r+d) ℚ :=
  Fin.addCases v (fun _ => 0)

lemma padded {v : Data h r ℚ} (hv : Basis 1 v) (d : ℕ) :
    Basis 1 (append v d) := by
  intro a b i j s k
  rw [Fin.sum_univ_add]
  simpa [append] using hv a b i j s k

#print axioms block
#print axioms bounds
#print axioms padded
end
end Rectangles.Grid.Binary.SquareCode
