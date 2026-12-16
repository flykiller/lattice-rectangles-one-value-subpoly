import BinaryLeaves

/- Evaluate the work of the circuit which was selected, including
   linear operations. Its tally is independent of any existence proof. -/
namespace Rectangles.Grid.Binary
open Finset Rectangles.Grid.Fast Cube.Drawing
open scoped Classical
noncomputable section

def space (I J K : Type) :=
  Nat.card I * Nat.card J + Nat.card J * Nat.card K + Nat.card I * Nat.card K

def circuitWork {I J K : Type} [Fintype J] : Circuit I J K → ℕ
  | @Circuit.plain a b c _ => 2 * (Nat.card a * Nat.card b * Nat.card c)
  | @Circuit.rename _ _ _ a b c _ _ _ _ _ t => circuitWork t + 2 * space a b c
  | @Circuit.pad _ _ _ a b c _ _ _ _ _ t => circuitWork t + 2 * space a b c
  | @Circuit.useBlock d a b c _ t =>
      Nat.card d.R * circuitWork t +
        (2*Nat.card d.R + 1) * space (d.I × a) (d.J × b) (d.K × c)

lemma work_eq {I J K : Type} [Fintype J] {c : Circuit I J K} {p a : ℕ}
    (h : Counts c p a) : circuitWork c = a := by
  induction h <;> simp_all only [circuitWork,space,area,Nat.card_eq_fintype_card]

def treeWork {n : ℕ} {g : BitGraph n} {S : Finset (Fin n)} : g.MergeTree S → ℕ
  | .empty => 0
  | .single _ => 0
  | .node _ c x y => treeWork x + treeWork y + circuitWork c

lemma tree_eq {n : ℕ} {g : BitGraph n} {S : Finset (Fin n)}
    {t : g.MergeTree S} {k a : ℕ} (h : TreeWork t k a) : treeWork t = a := by
  induction h with
  | leaf => rfl
  | join _ hc _ _ hx hy => rw [treeWork,hx,hy,work_eq hc]

lemma Planned.time {m T : ℕ} {b : Book m} {g : BitGraph (2^m)} (h : Planned b g T) :
    treeWork (b.library.order (2^m) g) ≤ 2^T := by
  obtain ⟨_,a,he,ha⟩ := h
  exact (tree_eq he).le.trans ha

#print axioms work_eq
#print axioms tree_eq
#print axioms Planned.time
end
end Rectangles.Grid.Binary
