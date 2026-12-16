import Capacity
import Mathlib.Data.Nat.Log

namespace Rectangles.Grid
open Finset
noncomputable section

def pad {n : ℕ} (a : Fin n → ℚ) (x : Fin (2^Nat.clog 2 n)) : ℚ :=
  if h : x.val < n then a ⟨x.val,h⟩ else 0

theorem pad_product {n : ℕ} (a b : Fin n → ℚ) :
    ∑ i, pad a i * pad b i = ∑ i, a i * b i := by
  let f := Fin.castLEEmb (Nat.le_pow_clog (by decide : 1 < 2) n)
  symm
  calc
    _ = ∑ i ∈ univ.map f, pad a i * pad b i := by
      rw [sum_map]
      exact sum_congr rfl fun i _ => by simp [pad,f]
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      have hh : ¬ i.val < n := by
        intro h
        exact hi (mem_map.mpr ⟨⟨i.val,h⟩,mem_univ _,Fin.ext rfl⟩)
      simp [pad,hh]

def SwapKernel.padded {A B : Type} (s : SwapKernel A B) : SwapKernel A B where
  count := s.count
  scale := s.scale
  pos := s.pos
  rank r i := 2^Nat.clog 2 (s.rank r i)
  value := s.value
  left r i a b := pad (s.left r i a b)
  right r i a b := pad (s.right r i a b)
  total := s.total
  cut r i x y u v := by
    rw [s.cut r]
    exact (pad_product (s.left r i x _) (s.right r i _ v)).symm

def paddedBoxes {J : Type} [Fintype J] [DecidableEq J] (a b : J → ℕ) : Boxes where
  J := J
  A j := Fin (2^a j)
  B j := Fin (2^b j)
  op j := ((bitBoxes a b).op j).padded

def portBits {J : Type} [Fintype J] [DecidableEq J] (a b : J → ℕ)
    (r : Bool) (p : (paddedBoxes a b).Pages) (j : J) :=
  Nat.clog 2 (((bitBoxes a b).op j).rank r (p j))

theorem padded_size {J : Type} [Fintype J] [DecidableEq J] (a b : J → ℕ)
    (r : Bool) (p : (paddedBoxes a b).Pages) :
    Fintype.card ((paddedBoxes a b).Ports r p) = 2^(∑ j, portBits a b r p j) := by
  unfold Boxes.Ports
  rw [Fintype.card_pi,← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun j _ => Fintype.card_fin _

#print axioms pad_product
#print axioms padded_size
end
end Rectangles.Grid
