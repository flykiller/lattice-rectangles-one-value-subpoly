/- Geometric core from the supplied single-value project,
   lean36/prefix/Corners.lean. Only its import header was replaced.
   Pair is the same abbreviation as in lean36/prefix/Rectangles.lean. -/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

abbrev Rectangles.Pair := ℕ × ℕ

/- A geometric specification independent of the counting formula.
   Only the four vertices, the midpoint equations and a dot product
   enter the definition of a rectangle. -/
namespace Rectangles.Geometry
open Finset

abbrev Vertices := Finset Pair

def gridPoints (n : ℕ) := range n ×ˢ range n
def four (A B C D : Pair) : Vertices := {A,B,C,D}

def perpendicular (A B C : Pair) : Prop :=
  ((B.1 : ℤ)-A.1)*(C.1-A.1) + ((B.2 : ℤ)-A.2)*(C.2-A.2) = 0

structure Corner (A B C D : Pair) : Prop where
  side₁ : A ≠ B
  side₂ : A ≠ C
  mid₁ : A.1 + D.1 = B.1 + C.1
  mid₂ : A.2 + D.2 = B.2 + C.2
  orth : perpendicular A B C

def IsRectangle (S : Vertices) : Prop :=
  ∃ A B C D, S = four A B C D ∧ Corner A B C D

noncomputable def rectangles (n : ℕ) : Finset Vertices := by
  classical
  exact ((gridPoints n).powersetCard 4).filter IsRectangle

theorem memRectangles {n : ℕ} {S : Vertices} :
    S ∈ rectangles n ↔ (S ⊆ gridPoints n ∧ S.card = 4) ∧ IsRectangle S := by
  classical
  simp only [rectangles,mem_filter,mem_powersetCard]

variable {A B C D : Pair}

theorem Corner.flip (h : Corner A B C D) : Corner A C B D := by
  refine ⟨h.side₂,h.side₁,h.mid₁.trans (add_comm _ _),h.mid₂.trans (add_comm _ _),?_⟩
  have he := h.orth
  unfold perpendicular at *
  rw [mul_comm _ ((B.1 : ℤ)-_),mul_comm _ ((B.2 : ℤ)-_)]
  exact he

theorem Corner.turn (h : Corner A B C D) : Corner B D A C := by
  obtain ⟨hab,hac,hx,hy,ho⟩ := h
  refine ⟨?_,Ne.symm hab,by omega,by omega,?_⟩
  · intro e
    subst D
    exact hac (Prod.ext (by omega) (by omega))
  · unfold perpendicular at ho ⊢
    rw [show (D.1:ℤ)-B.1 = C.1-A.1 by omega,show (D.2:ℤ)-B.2 = C.2-A.2 by omega]
    linear_combination -ho

def Before (A B : Pair) : Prop := A.2 < B.2 ∨ (A.2 = B.2 ∧ A.1 ≤ B.1)

theorem Before.trans {X Y Z : Pair} (h : Before X Y) (g : Before Y Z) :
    Before X Z := by unfold Before at *; omega

theorem firstVertex (A B C D : Pair) :
    ∃ V ∈ four A B C D, ∀ U ∈ four A B C D, Before V U := by
  have least (S : Vertices) (hn : S.Nonempty) :
      ∃ V ∈ S, ∀ U ∈ S, Before V U := by
    induction S using Finset.induction_on with
    | empty => simp at hn
    | @insert a s _ ih =>
      by_cases h : s.Nonempty
      · obtain ⟨v,hv,hv'⟩ := ih h
        by_cases ha : Before a v
        · refine ⟨a,mem_insert_self _ _,?_⟩
          intro u hu
          rcases mem_insert.mp hu with rfl|hs
          · simp [Before]
          · exact ha.trans (hv' u hs)
        · refine ⟨v,mem_insert_of_mem hv,?_⟩
          intro u hu
          rcases mem_insert.mp hu with rfl|hs
          · unfold Before at *; omega
          · exact hv' u hs
      · rw [not_nonempty_iff_eq_empty.mp h]
        simp [Before]
  exact least _ ⟨A,by simp [four]⟩

theorem firstCorner {S : Vertices} (hs : IsRectangle S) :
    ∃ A B C D, S = four A B C D ∧ Corner A B C D ∧ Before A B ∧ Before A C := by
  obtain ⟨a,b,c,d,rfl,h⟩ := hs
  obtain ⟨v,hv,hl⟩ := firstVertex a b c d
  simp only [four,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,_,rfl,h,hl _ (by simp [four]),hl _ (by simp [four])⟩
  · refine ⟨_,_,_,_,?_,h.turn,hl _ (by simp [four]),hl _ (by simp [four])⟩
    ext; simp only [four,mem_insert,mem_singleton]; tauto
  · refine ⟨_,_,_,_,?_,h.flip.turn,hl _ (by simp [four]),hl _ (by simp [four])⟩
    ext; simp only [four,mem_insert,mem_singleton]; tauto
  · refine ⟨_,_,_,_,?_,h.turn.turn,hl _ (by simp [four]),hl _ (by simp [four])⟩
    ext; simp only [four,mem_insert,mem_singleton]; tauto

theorem sideOrder (h : Corner A B C D) (hb : Before A B) (hc : Before A C) :
    (A.1 < B.1 ∧ C.1 ≤ A.1 ∧ A.2 < C.2) ∨ (A.1 < C.1 ∧ B.1 ≤ A.1 ∧ A.2 < B.2) := by
  obtain ⟨hab,hac,_,_,ho⟩ := h
  simp only [ne_eq,Prod.ext_iff] at hab hac
  unfold Before at hb hc
  unfold perpendicular at ho
  by_cases h1 : A.1 < B.1
  · by_cases h2 : A.1 < C.1
    · have hp := mul_pos (show (0:ℤ) < (B.1:ℤ)-A.1 by omega)
        (show (0:ℤ) < (C.1:ℤ)-A.1 by omega)
      have hn := mul_nonneg (show (0:ℤ) ≤ (B.2:ℤ)-A.2 by omega)
        (show (0:ℤ) ≤ (C.2:ℤ)-A.2 by omega)
      omega
    · left; omega
  · by_cases h2 : A.1 < C.1
    · right; omega
    · have hp := mul_pos (show (0:ℤ) < (B.2:ℤ)-A.2 by omega)
        (show (0:ℤ) < (C.2:ℤ)-A.2 by omega)
      have hn := mul_nonneg_of_nonpos_of_nonpos (show (B.1:ℤ)-A.1 ≤ 0 by omega)
        (show (C.1:ℤ)-A.1 ≤ 0 by omega)
      omega

/-- Edges (a,b) and (−c,d) are encoded by ((a,b),(d,c)). -/
abbrev Frame := Pair × Pair
def Valid (f : Frame) :=
  0 < f.1.1 ∧ 0 < f.2.1 ∧ f.1.1*f.2.2 = f.1.2*f.2.1

def bottom (f : Frame) (t : Pair) : Pair := (t.1+f.2.2,t.2)
def right (f : Frame) (t : Pair) : Pair := (t.1+f.2.2+f.1.1,t.2+f.1.2)
def left (f : Frame) (t : Pair) : Pair := (t.1,t.2+f.2.1)
def top (f : Frame) (t : Pair) : Pair := (t.1+f.1.1,t.2+f.1.2+f.2.1)
def draw (f : Frame) (t : Pair) := four (bottom f t) (right f t) (left f t) (top f t)

theorem canonical (h : Corner A B C D) (hb : Before A B)
    (hs : A.1 < B.1 ∧ C.1 ≤ A.1 ∧ A.2 < C.2) :
    ∃ f t, Valid f ∧ four A B C D = draw f t := by
  refine ⟨((B.1-A.1,B.2-A.2),(C.2-A.2,A.1-C.1)),(C.1,A.2),?_,?_⟩
  · unfold Before at hb
    simp only [Valid]
    refine ⟨by omega,by omega,?_⟩
    have ho := h.orth
    unfold perpendicular at ho
    have he : (((B.1-A.1 : ℕ)*(A.1-C.1) : ℕ):ℤ) =
        (((B.2-A.2 : ℕ)*(C.2-A.2) : ℕ):ℤ) := by
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hs.1.le,Nat.cast_sub hs.2.1,
        Nat.cast_sub (show A.2 ≤ B.2 by omega),Nat.cast_sub hs.2.2.le]
      linear_combination -ho
    exact_mod_cast he
  · have := h.mid₁
    have := h.mid₂
    unfold Before at hb
    unfold draw
    congr 1 <;> apply Prod.ext <;> simp only [bottom,right,left,top] <;> omega

theorem representation {S : Vertices} (hs : IsRectangle S) :
    ∃ f t, Valid f ∧ S = draw f t := by
  obtain ⟨A,B,C,D,rfl,h,hb,hc⟩ := firstCorner hs
  rcases sideOrder h hb hc with e|e
  · exact canonical h hb e
  · rw [show four A B C D = four A C B D by
      ext; simp only [four,mem_insert,mem_singleton]; tauto]
    exact canonical h.flip hc e

theorem drawRect {f : Frame} (hf : Valid f) (t : Pair) : IsRectangle (draw f t) := by
  refine ⟨_,_,_,_,rfl,?_,?_,?_,?_,?_⟩
  all_goals simp only [bottom,right,left,top,ne_eq,Prod.ext_iff,perpendicular]
  all_goals unfold Valid at hf
  all_goals try omega
  have he : (f.1.1:ℤ)*f.2.2 = (f.1.2:ℤ)*f.2.1 := by exact_mod_cast hf.2.2
  push_cast
  linear_combination -he

theorem drawCard {f : Frame} (hf : Valid f) (t : Pair) : (draw f t).card = 4 := by
  unfold Valid at hf
  have h1 : bottom f t ∉ ({right f t,left f t,top f t} : Vertices) := by
    simp only [mem_insert,mem_singleton,Prod.ext_iff,bottom,right,left,top]; omega
  have h2 : right f t ∉ ({left f t,top f t} : Vertices) := by
    simp only [mem_insert,mem_singleton,Prod.ext_iff,right,left,top]; omega
  have h3 : left f t ∉ ({top f t} : Vertices) := by
    simp only [mem_singleton,Prod.ext_iff,left,top]; omega
  rw [draw,four,card_insert_of_notMem h1,card_insert_of_notMem h2,
    card_insert_of_notMem h3,card_singleton]

def rightmost (A B : Pair) : Prop := B.1 < A.1 ∨ (B.1 = A.1 ∧ A.2 ≤ B.2)
def leftmost (A B : Pair) : Prop := A.1 < B.1 ∨ (A.1 = B.1 ∧ B.2 ≤ A.2)

theorem extreme {f : Frame} (hf : Valid f) (t : Pair) (U : Pair) (h : U ∈ draw f t) :
    Before (bottom f t) U ∧ rightmost (right f t) U ∧ leftmost (left f t) U := by
  simp only [draw,four,mem_insert,mem_singleton] at h
  unfold Valid at hf
  rcases h with rfl|rfl|rfl|rfl <;>
    simp [Before,rightmost,leftmost,bottom,right,left,top] <;> omega

theorem drawUnique {f g : Frame} {t u : Pair} (hf : Valid f) (hg : Valid g)
    (e : draw f t = draw g u) : f = g ∧ t = u := by
  have h (V : Pair) (hv : V ∈ draw f t) := extreme hg u V (e ▸ hv)
  have k (V : Pair) (hv : V ∈ draw g u) := extreme hf t V (e.symm ▸ hv)
  have h1 := (h (bottom f t) (by simp [draw,four])).1
  have k1 := (k (bottom g u) (by simp [draw,four])).1
  have h2 := (h (right f t) (by simp [draw,four])).2.1
  have k2 := (k (right g u) (by simp [draw,four])).2.1
  have h3 := (h (left f t) (by simp [draw,four])).2.2
  have k3 := (k (left g u) (by simp [draw,four])).2.2
  simp only [Before,rightmost,leftmost,bottom,right,left] at h1 k1 h2 k2 h3 k3
  simp only [Prod.ext_iff]
  omega

def width (f : Frame) := f.1.1 + f.2.2
def height (f : Frame) := f.1.2 + f.2.1
def places (n : ℕ) (f : Frame) := range (n-width f) ×ˢ range (n-height f)

theorem fits (n : ℕ) (f : Frame) (t : Pair) :
    draw f t ⊆ gridPoints n ↔ t ∈ places n f := by
  simp only [draw,four,insert_subset_iff,singleton_subset_iff,gridPoints,places,
    mem_product,mem_range,width,height,bottom,right,left,top]
  omega

#print axioms representation
#print axioms drawUnique
end Rectangles.Geometry
