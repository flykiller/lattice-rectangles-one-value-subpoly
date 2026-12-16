import FastLabels
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Rectangles.Fast
open Finset Geometry

def located (n : ℕ) : Finset (Σ _ : Label, Pair) :=
  (labels (n-1)).sigma fun l => places n (frame l)

theorem label_bijection (n : ℕ) :
    (located n).card = (rectangles n).card := by
  apply card_bij (fun lt _ => draw (frame lt.1) lt.2)
  · intro lt hlt
    obtain ⟨hl,ht⟩ := mem_sigma.mp hlt
    have hf := frame_valid (labels_iff.mp hl).1
    exact memRectangles.mpr ⟨⟨(fits _ _ _).mpr ht,drawCard hf _⟩,drawRect hf _⟩
  · rintro ⟨l,t⟩ hlt ⟨r,u⟩ hru he
    have hl : Proper l := (labels_iff.mp (mem_sigma.mp hlt).1).1
    have hr : Proper r := (labels_iff.mp (mem_sigma.mp hru).1).1
    obtain ⟨hf,ht⟩ := drawUnique (frame_valid hl) (frame_valid hr) he
    have : l = r := frame_unique hl hr hf
    change t = u at ht
    subst r u
    rfl
  · intro S hS
    obtain ⟨⟨hsub,_⟩,hrect⟩ := memRectangles.mp hS
    obtain ⟨f,t,hf,rfl⟩ := representation hrect
    obtain ⟨l,hl,rfl⟩ := frame_exists hf
    have ht := (fits _ _ _).mp hsub
    exact ⟨⟨l,t⟩,mem_sigma.mpr ⟨labels_cover hl ht,ht⟩,rfl⟩

theorem label_count (n : ℕ) :
    ((rectangles n).card:ℤ) = ∑ l ∈ labels (n-1), ((places n (frame l)).card:ℤ) := by
  rw [← label_bijection,located,card_sigma,Nat.cast_sum]

#print axioms label_bijection
end Rectangles.Fast
