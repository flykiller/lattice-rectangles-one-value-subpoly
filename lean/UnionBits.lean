import BitGraph

/- The bits which become internal on joining two disjoint vertex sets
   consist precisely of the bits shared by their two external tables. -/
namespace Rectangles.Grid.BitGraph
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (g : BitGraph n) (A B : Finset (Fin n))

def inside (e : g.E) := g.src e ∈ A ∧ g.dst e ∈ A

def border (e : g.E) := (g.src e ∈ A ∨ g.dst e ∈ A) ∧ ¬ g.inside A e

def common (e : g.E) := g.border A e ∧ g.border B e

abbrev Core := {e : g.E // g.inside A e} → Bool
abbrev Crossing := {e : g.E // g.common A B e} → Bool

theorem alone (h : Disjoint A B) (e : g.E) (hi : g.inside A e) :
    ¬ g.inside B e := fun hb => disjoint_left.mp h hi.1 hb.1

theorem shared_in (h : Disjoint A B) (e : g.E) (he : g.common A B e) :
    g.inside (A ∪ B) e := by
  have h₁ : g.src e ∈ A → g.src e ∉ B := fun ha hb => disjoint_left.mp h ha hb
  have h₂ : g.dst e ∈ A → g.dst e ∉ B := fun ha hb => disjoint_left.mp h ha hb
  simp only [common,border,inside] at he
  simp only [inside,mem_union]
  tauto

theorem in_union (e : g.E) (he : g.inside (A ∪ B) e)
    (ha : ¬ g.inside A e) (hb : ¬ g.inside B e) : g.common A B e := by
  simp only [inside,mem_union] at he ha hb
  simp only [common,border,inside]
  tauto

def splitCore (h : Disjoint A B) :
    g.Core (A ∪ B) ≃ g.Crossing A B × g.Core A × g.Core B where
  toFun x :=
    (fun e => x ⟨e.val,g.shared_in A B h _ e.property⟩,
     fun e => x ⟨e.val,mem_union_left _ e.property.1,mem_union_left _ e.property.2⟩,
     fun e => x ⟨e.val,mem_union_right _ e.property.1,mem_union_right _ e.property.2⟩)
  invFun x e :=
    if ha : g.inside A e.val then x.2.1 ⟨e.val,ha⟩ else
    if hb : g.inside B e.val then x.2.2 ⟨e.val,hb⟩ else
      x.1 ⟨e.val,g.in_union A B e.val e.property ha hb⟩
  left_inv x := by
    funext e
    dsimp
    split
    · rfl
    split <;> rfl
  right_inv x := by
    refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_) (funext fun e => ?_))
    · dsimp
      rw [dite_eq_right e.property.1.2,dite_eq_right e.property.2.2]
    · dsimp
      rw [dite_eq_left e.property]
    · dsimp
      rw [dite_eq_right (g.alone B A h.symm _ e.property),dite_eq_left e.property]

def fill (x : g.E → Bool) (z : g.Core A) : g.E → Bool :=
  fun e => if he : g.inside A e then z ⟨e,he⟩ else x e

def bridge (x : g.E → Bool) (z : g.Crossing A B) : g.E → Bool :=
  fun e => if he : g.common A B e then z ⟨e,he⟩ else x e

def tableOn (x : g.E → Bool) : ℚ := ∑ y : g.Core A, ∏ i ∈ A, g.table i (g.fill A x y)

theorem tableOn_ext (x y : g.E → Bool)
    (h : ∀ e, g.border A e → x e = y e) : g.tableOn A x = g.tableOn A y := by
  apply sum_congr rfl
  intro z _
  apply prod_congr rfl
  intro i hi
  apply g.own
  intro e he
  unfold fill
  split
  · rfl
  next hh =>
    apply h
    refine ⟨?_,hh⟩
    rcases he with rfl | rfl
    · exact Or.inl hi
    · exact Or.inr hi

#print axioms splitCore
#print axioms tableOn_ext
end
end Rectangles.Grid.BitGraph
