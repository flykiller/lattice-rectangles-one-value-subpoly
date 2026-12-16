import BinaryProper

namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

def lines (b : Pair n → ℕ) : Wiring n where
  E := Σ e, Fin (b e)
  src k := k.1.val.1
  dst k := k.1.val.2

variable {g : BitGraph n} (hg : Loopless g)

def pairOf (e : g.E) : Pair n :=
  if h : g.src e < g.dst e then ⟨(g.src e,g.dst e),h⟩
  else ⟨(g.dst e,g.src e),lt_of_le_of_ne (le_of_not_gt h) (hg e).symm⟩

lemma pair_ends (e : g.E) :
    joins (g.src e) (g.dst e) (pairOf hg e).val.1 (pairOf hg e).val.2 := by
  rw [pairOf]
  split <;> simp [joins]

lemma pair_iff (e : g.E) (p : Pair n) :
    pairOf hg e = p ↔ joins (g.src e) (g.dst e) p.val.1 p.val.2 := by
  rw [← joins_pair]
  rcases pair_ends hg e with ⟨h,h'⟩|⟨h,h'⟩
  · rw [h,h']
  · rw [h,h']
    simp only [joins]
    tauto

lemma size_pair (p : Pair n) :
    Fintype.card {e // pairOf hg e = p} = lengths g p := by
  rw [Fintype.card_subtype,lengths,BitGraph.width]
  congr 1
  ext e
  simp only [mem_filter,pair_iff,joins]

lemma local_slots {N : ℕ} (b : Pair n → ℕ) (h : ∀ p, lengths g p ≤ N*b p)
    (p : Pair n) :
    Nonempty ({e // pairOf hg e = p} ↪ Fin N × Fin (b p)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [size_pair,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact h p


def shuffle (b : Pair n → ℕ) (N : ℕ) :
    (Σ p, Fin N × Fin (b p)) ≃ Fin N × (Σ p, Fin (b p)) where
  toFun x := (x.2.1,⟨x.1,x.2.2⟩)
  invFun x := ⟨x.2.1,x.1,x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {N : ℕ} (b : Pair n → ℕ) (h : ∀ p, lengths g p ≤ N*b p)

def address : g.E ↪ Fin N × (lines b).E :=
  let loc (p : Pair n) := Classical.choice (local_slots hg b h p)
  let emb := Function.Embedding.sigmaMap (β:=fun p => {e // pairOf hg e = p})
    (β':=fun p => Fin N × Fin (b p)) (Function.Embedding.refl _) loc
  ((Equiv.sigmaFiberEquiv (pairOf hg)).symm.toEmbedding.trans emb).trans
    (shuffle b N).toEmbedding

def pack : Slots g.wires (lines b) where
  J := Fin N
  perm _ := Equiv.refl _
  addr := address hg b h
  placed i e := by
    change (i=g.src e ∨ i=g.dst e) ↔
      (i=(pairOf hg e).val.1 ∨ i=(pairOf hg e).val.2)
    rcases pair_ends hg e with ⟨a,a'⟩|⟨a,a'⟩
    · rw [a,a']
    · rw [a,a',or_comm]

#print axioms pack
end
end Rectangles.Grid.Binary
