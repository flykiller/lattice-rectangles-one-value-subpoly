import RowDigits
import StateSum

/- For each fixed history the table on the first side factors over rows,
   also at inputs outside the image of the alphabet coding. -/
namespace Rectangles.Compact.Boundary
open Finset Rectangles.Subpower Network
noncomputable section

lemma grid_prod (r : ℕ) (f : ℕ → ℕ) :
    (∏ u : Fin r, ∏ i : Fin r, f (i.val*r+u.val)) = ∏ j ∈ range (r*r), f j := by
  rw [prod_comm,← Fintype.prod_prod_type (fun p : Fin r × Fin r => f (p.1.val*r+p.2.val))]
  trans ∏ j : Fin (r*r), f j.val
  · apply Fintype.prod_equiv finProdFinEquiv
    intro p
    change f (p.1.val*r+p.2.val) = f (p.2.val+r*p.1.val)
    rw [Nat.mul_comm,Nat.add_comm]
  · exact prod_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.isLt)
      (fun _ _ _ _ he => Fin.ext he) (fun j hj => ⟨⟨j,mem_range.mp hj⟩,mem_univ _,rfl⟩)
      (fun _ _ => rfl)

lemma select_prod {ι : Type} [Fintype ι] (f : ι → ℕ) (p : ι → Prop)
    [DecidablePred p] [Decidable (∀ i, p i)] :
    (∏ i, if p i then f i else 0) = if ∀ i, p i then ∏ i, f i else 0 := by
  by_cases h : ∀ i, p i
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable {r b : ℕ}

def weight (n : ℕ) (x : History (r*r)) (u : Fin r) (d : Line r b) : ℕ :=
  ∏ i : Fin r, let j := i.val*r+u.val
    localWeight (2^b) (digit (2^b) (n-1) j)
      (d i).1.1.val (d i).1.2.val (d i).2.1.val (d i).2.2.val
      (get start x j) (get start x (j+1))

theorem weight_prod (n : ℕ) (x : History (r*r)) (z : FourWords r b) :
    (∏ u : Fin r, weight n x u (strips z u)) = fixed n x z := by
  exact grid_prod r (fun j => localWeight (2^b) (digit (2^b) (n-1) j)
      (digit (2^b) z.1.1.val j) (digit (2^b) z.1.2.val j)
      (digit (2^b) z.2.1.val j) (digit (2^b) z.2.2.val j)
      (get start x j) (get start x (j+1)))

#print axioms weight_prod
end
end Rectangles.Compact.Boundary
