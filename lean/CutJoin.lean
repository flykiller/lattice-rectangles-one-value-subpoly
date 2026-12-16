import UnionBits

namespace Rectangles.Grid.BitGraph
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (g : BitGraph n) (A B : Finset (Fin n))

theorem shared_or_out (h : Disjoint A B) (e : g.E)
    (hh : g.border A e ∨ g.border B e) :
    g.inside (A ∪ B) e ↔ g.common A B e := by
  refine ⟨fun he => ?_,g.shared_in A B h e⟩
  have h₁ : g.src e ∈ A → g.src e ∉ B := fun ha hb => disjoint_left.mp h ha hb
  have h₂ : g.dst e ∈ A → g.dst e ∉ B := fun ha hb => disjoint_left.mp h ha hb
  simp only [inside,border] at hh
  apply g.in_union A B e he <;> unfold inside <;> tauto

theorem on_edge (h : Disjoint A B) (x : g.E → Bool) (z : g.Core (A ∪ B))
    (e : g.E) (hh : g.border A e ∨ g.border B e) :
    g.fill (A ∪ B) x z e = g.bridge A B x ((g.splitCore A B h) z).1 e := by
  by_cases hu : g.inside (A ∪ B) e
  · rw [fill,bridge,dite_eq_left hu,dite_eq_left ((g.shared_or_out A B h e hh).mp hu)]
    rfl
  · rw [fill,bridge,dite_eq_right hu,
      dite_eq_right (mt (g.shared_or_out A B h e hh).mpr hu)]

theorem break_product (h : Disjoint A B) (x : g.E → Bool) (z : g.Core (A ∪ B)) :
    ∏ i ∈ A ∪ B, g.table i (g.fill (A ∪ B) x z) =
    let q := g.splitCore A B h z
    let y := g.bridge A B x q.1
    (∏ i ∈ A, g.table i (g.fill A y q.2.1)) *
      ∏ i ∈ B, g.table i (g.fill B y q.2.2) := by
  rw [prod_union h]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i hi => ?_)
  · apply g.own
    intro e he
    by_cases ha : g.inside A e
    · have hu : g.inside (A ∪ B) e :=
        ⟨mem_union_left _ ha.1,mem_union_left _ ha.2⟩
      rw [fill,fill,dite_eq_left hu,dite_eq_left ha]
      rfl
    · rw [g.on_edge A B h x z e (Or.inl ⟨?_,ha⟩),fill,dite_eq_right ha]
      rcases he with rfl | rfl
      · exact Or.inl hi
      · exact Or.inr hi
  · apply g.own
    intro e he
    by_cases hb : g.inside B e
    · have hu : g.inside (A ∪ B) e :=
        ⟨mem_union_right _ hb.1,mem_union_right _ hb.2⟩
      rw [fill,fill,dite_eq_left hu,dite_eq_left hb]
      rfl
    · rw [g.on_edge A B h x z e (Or.inr ⟨?_,hb⟩),fill,dite_eq_right hb]
      rcases he with rfl | rfl
      · exact Or.inl hi
      · exact Or.inr hi

theorem join_value (h : Disjoint A B) (x : g.E → Bool) :
    g.tableOn (A ∪ B) x =
    ∑ y : g.Crossing A B, g.tableOn A (g.bridge A B x y) *
      g.tableOn B (g.bridge A B x y) := by
  let eval (q : g.Crossing A B × g.Core A × g.Core B) :=
    let z := g.bridge A B x q.1
    (∏ i ∈ A, g.table i (g.fill A z q.2.1)) *
      ∏ i ∈ B, g.table i (g.fill B z q.2.2)
  calc
    _ = ∑ q, eval q :=
      (sum_congr rfl fun z _ => g.break_product A B h x z).trans
        ((g.splitCore A B h).sum_comp eval)
    _ = _ := by
      simp only [Fintype.sum_prod_type,eval,tableOn,sum_mul]
      simp only [mul_sum]

def allCore : g.Core univ ≃ (g.E → Bool) where
  toFun z e := z ⟨e,mem_univ _,mem_univ _⟩
  invFun x e := x e.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem root_value (x : g.E → Bool) : g.tableOn univ x = g.value := by
  rw [g.sum_table,← g.allCore.sum_comp (fun y => ∏ i, g.table i y)]
  apply sum_congr rfl
  intro z _
  have hh : g.fill univ x z = g.allCore z := by
    funext e
    rw [fill,dite_eq_left (show g.inside univ e from ⟨mem_univ _,mem_univ _⟩)]
    rfl
  rw [hh]

#print axioms break_product
#print axioms join_value
#print axioms root_value
end
end Rectangles.Grid.BitGraph
