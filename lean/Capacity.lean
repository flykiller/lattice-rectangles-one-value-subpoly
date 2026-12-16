import Boxes

namespace Rectangles.Grid
open Finset
noncomputable section

def twoSizes {n : ℕ} (i : Fin n) : Nat.Partition (2*n) where
  parts := Multiset.replicate i.val 2 + Multiset.replicate (2*n-2*i.val) 1
  parts_pos := by
    intro x h
    rcases Multiset.mem_add.mp h with h|h
    · have h' := Multiset.eq_of_mem_replicate h
      omega
    · have h' := Multiset.eq_of_mem_replicate h
      omega
  parts_sum := by
    simp
    omega

theorem sufficient (n : ℕ) : ∃ h, n ≤ partCount h := by
  refine ⟨2*n,?_⟩
  have hh : Function.Injective (@twoSizes n) := by
    intro x y he
    have hc := congrArg (fun p : Nat.Partition (2*n) => p.parts.count 2) he
    simp [twoSizes,Multiset.count_replicate] at hc
    exact Fin.ext hc
  simpa only [Fintype.card_fin,partCount] using Fintype.card_le_of_injective _ hh

def level (a : ℕ) := Nat.find (sufficient (2^a))

theorem enough (a : ℕ) : 2^a ≤ partCount (level a) := Nat.find_spec (sufficient _)

theorem least {a h : ℕ} (hh : 2^a ≤ partCount h) : level a ≤ h :=
  Nat.find_min' (sufficient _) hh

def bitBoxes {J : Type} [Fintype J] [DecidableEq J] (a b : J → ℕ) : Boxes where
  J := J
  A j := Fin (2^(a j))
  B j := Fin (2^(b j))
  op j := words (enough (a j)) (enough (b j))

theorem common_indices {J : Type} [Fintype J] [DecidableEq J] (a b : J → ℕ)
    (j : J) (i : Fin (((bitBoxes a b).op j).count)) :
    0 < ((bitBoxes a b).op j).rank true i ∧
    0 < ((bitBoxes a b).op j).rank false i := by
  exact ⟨ranks_pos (2*level (a j)) (upper (h:=level (a j)) (k:=level (b j)) true i),
    ranks_pos (2*level (a j)) (upper (h:=level (a j)) (k:=level (b j)) false i)⟩

#print axioms bitBoxes
#print axioms common_indices
end
end Rectangles.Grid
