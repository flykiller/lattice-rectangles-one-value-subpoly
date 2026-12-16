import BinaryGrowth
import CubeEnergy

/- Work with each unordered pair exactly once. Loops, if present, are
   private variables and have zero weight in the energy. -/
namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

abbrev Pair (r : ℕ) := {e : Fin r × Fin r // e.1 < e.2}

section
variable {r : ℕ}

lemma pairs_sum {M : Type} [AddCommMonoid M] (f : Fin r → Fin r → M) :
    ∑ p : Pair r, f p.val.1 p.val.2 =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
  let s := univ.filter (fun p : Fin r × Fin r => p.1 < p.2)
  rw [← sum_subtype (p:=fun p : Fin r × Fin r => p.1 < p.2)
    s (by simp [s]) (fun k => f k.1 k.2)]
  rw [show s = _ from rfl, sum_filter,Fintype.sum_prod_type]

lemma all_pairs {M : Type} [AddCommMonoid M] (f : Fin r → Fin r → M) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) +
      ∑ p : Pair r, (f p.val.1 p.val.2 + f p.val.2 p.val.1) := by
  rw [sum_add_distrib,pairs_sum f,pairs_sum (fun j i => f i j)]
  conv_rhs => rhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  conv_rhs => lhs; rw [← Fintype.sum_ite_eq i (f i)]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · simp [h]
  · simp [h,h.ne',not_lt.mpr h.le]

lemma count_pairs (r : ℕ) : r + 2 * Fintype.card (Pair r) = r^2 := by
  simpa [pow_two,mul_comm,add_comm] using (all_pairs (r:=r) (fun _ _ => (1:ℕ))).symm

lemma energy_pairs (g : BitGraph r) :
    g.energy = ∑ p : Pair r, g.width p.val.1 p.val.2 ^ 2 :=
  (pairs_sum (fun i j => g.width i j ^ 2)).symm

abbrev joins {X : Type} (x y a b : X) : Prop :=
  (x=a ∧ y=b) ∨ (x=b ∧ y=a)

lemma joins_ne {X : Type} {x y a b : X} (h : a ≠ b) (hf : joins x y a b) : x ≠ y := by
  rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact h.symm

lemma joins_pair {p q : Pair r} :
    joins p.val.1 p.val.2 q.val.1 q.val.2 ↔ p=q := by
  constructor
  · rintro (⟨h,k⟩ | ⟨h,k⟩)
    · exact Subtype.ext (Prod.ext h k)
    · have hp := p.property
      rw [h,k] at hp
      exact False.elim (lt_asymm hp q.property)
  · rintro rfl
    exact Or.inl ⟨rfl,rfl⟩

lemma width_sum (g : BitGraph r) (a b : Fin r) :
    g.width a b = ∑ e, if joins (g.src e) (g.dst e) a b then 1 else 0 := by
  simp only [BitGraph.width,card_filter,joins]

def wire (g : BitGraph r) (a b : Fin r) : ℕ := if a=b then 0 else g.width a b
lemma wire_swap (g : BitGraph r) (a b : Fin r) : wire g a b = wire g b a := by
  by_cases h : a = b
  · rw [h]
  · rw [wire,wire,ite_eq_right h,ite_eq_right (Ne.symm h),g.swap_width]

lemma twice_energy (g : BitGraph r) :
    ∑ a, ∑ b, wire g a b ^ 2 = 2*g.energy := by
  rw [all_pairs,energy_pairs,mul_sum]
  have hi : ∑ i, wire g i i ^ 2 = 0 := by simp [wire]
  rw [hi,zero_add]
  apply sum_congr rfl
  intro p _
  rw [wire_swap g p.val.2,← two_mul,wire,ite_eq_right p.property.ne]

lemma length_eq (g : BitGraph r) (e : g.E) :
    Cube.Drawing.length g e = g.width (g.src e) (g.dst e) := by
  rw [Cube.Drawing.length,Fintype.card_subtype,BitGraph.width]
  congr 1
  ext a
  simp only [mem_filter,mem_univ,true_and,Cube.Drawing.parallel]
  grind

lemma sumSq_eq (g : BitGraph r) (hd : ∀ e, g.src e ≠ g.dst e) :
    Cube.Drawing.sumSq g = g.energy := by
  have hw (i j : Fin r) : (∑ e, if joins (g.src e) (g.dst e) i j then
      g.width (g.src e) (g.dst e) else 0) = g.width i j ^ 2 := by
    conv_rhs => rw [pow_two]; lhs; rw [width_sum]
    rw [sum_mul]
    apply sum_congr rfl
    intro e _
    split
    next h =>
      rw [one_mul]
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact g.swap_width _ _
    · rw [zero_mul]
  simp only [Cube.Drawing.sumSq,length_eq,energy_pairs,← hw]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  let f (i j : Fin r) := if joins (g.src e) (g.dst e) i j then
      g.width (g.src e) (g.dst e) else 0
  rw [pairs_sum f]
  have he (i j : Fin r) :
      (if i < j then f i j else 0) =
      if min (g.src e) (g.dst e)=i ∧ max (g.src e) (g.dst e)=j
      then g.width (g.src e) (g.dst e) else 0 := by
    rcases lt_or_gt_of_ne (hd e) with h|h
    · simp only [min_eq_left h.le,max_eq_right h.le,f,joins]; grind
    · simp only [min_eq_right h.le,max_eq_left h.le,f,joins]; grind
  simp only [he]
  simp [ite_and]
end
#print axioms count_pairs
#print axioms twice_energy
#print axioms sumSq_eq
end
end Rectangles.Grid.Binary
