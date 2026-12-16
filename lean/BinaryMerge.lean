import BinaryIndices
import SquarePlan

namespace Rectangles.Grid.Cube.Drawing
open Finset Binary
open scoped Classical
noncomputable section

variable {n m : ℕ} {g : BitGraph n}
def boundary (g : BitGraph n) (A : Finset (Fin n)) :=
  Fintype.card {e // g.border A e}

lemma boundary_join (g : BitGraph n) (A B : Finset (Fin n)) (hs : Disjoint A B) :
    boundary g (A ∪ B) ≤ outerBits g A B + outerBits g B A := by
  simp only [boundary,outerBits,Fintype.card_subtype]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro e h
  rw [mem_union,mem_filter,mem_filter]
  rw [mem_filter] at h
  simp only [mem_union,mem_univ,true_and,BitGraph.common,
    BitGraph.border,BitGraph.inside] at h ⊢
  have ha := fun (h : g.src e ∈ A) => disjoint_left.mp hs h
  have hb := fun (h : g.dst e ∈ A) => disjoint_left.mp hs h
  tauto

lemma boundary_inner (g : BitGraph n) (A B : Finset (Fin n)) :
    innerBits g A B ≤ boundary g A := by
  simp only [boundary,innerBits,Fintype.card_subtype]
  apply card_le_card
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1⟩

lemma no_output {A B : Finset (Fin n)} (hs : Disjoint A B) (hu : A ∪ B = univ) :
    outerBits g A B = 0 := by
  rw [outerBits,Fintype.card_subtype,card_eq_zero,eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨hb,hn⟩ := (mem_filter.mp he).2
  apply hn
  apply (g.shared_or_out A B hs e (Or.inl hb)).mp
  simp [hu,BitGraph.inside]

lemma side_size (g : BitGraph n) (A B : Finset (Fin n)) :
    Fintype.card (g.Side A B) = 2^outerBits g A B := by
  unfold BitGraph.Side
  rw [Fintype.card_fun,Fintype.card_bool]
  rfl

lemma crossing_size (g : BitGraph n) (A B : Finset (Fin n)) :
    Fintype.card (g.Crossing A B) = 2^innerBits g A B := by
  unfold BitGraph.Crossing
  rw [Fintype.card_fun,Fintype.card_bool]
  rfl

def Shape (g : BitGraph n) (A B : Finset (Fin n)) (W : ℕ) :=
  innerBits g A B ≤ W ∧ outerBits g A B ≤ W ∧ outerBits g B A ≤ W

variable (d : Drawing g m) {s : Finset (Fin m)} {i : Fin m}
    {Y L : ℝ} {W : ℕ}

theorem shape_bound (hi : i ∈ s) (hs : 1 < s.card) (hY : 0 < Y)
    (hc : cost (d.fields Y) s i ≤ L) (hw : L * Y ≤ W) (x : Point m) :
    Shape g (d.arm s i x false) (d.arm s i x true) W := by
  rw [cost,ite_eq_left hs] at hc
  have hh (b : Bool) :
      innerBits g (d.arm s i x b) (d.arm s i x (!b)) ≤ W ∧
      outerBits g (d.arm s i x b) (d.arm s i x (!b)) ≤ W := by
    have hu := (le_sup' (fun v => max (packet (d.fields Y) s i v)
      (outside (d.fields Y) s i v)) (mem_univ (Function.update x i b))).trans hc
    rw [d.shared_count Y hi,d.external_count Y hi,max_le_iff,
      div_le_iff₀ hY,div_le_iff₀ hY] at hu
    exact ⟨by exact_mod_cast hu.1.trans hw,by exact_mod_cast hu.2.trans hw⟩
  exact ⟨(hh false).1,(hh false).2,(hh true).2⟩

#print axioms boundary_join
#print axioms no_output
#print axioms shape_bound
end
end Rectangles.Grid.Cube.Drawing
