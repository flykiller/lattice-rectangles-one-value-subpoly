import FiberChoice
import Mathlib.Tactic.LinearCombination

/- N² explicit tuples of axes from k disjoint pools of kN axes.
   Two of the affine tuples coincide in at most one coordinate. -/
namespace Rectangles.Grid.Fibers
open Finset Cube
noncomputable section

abbrev Cells (k n : ℕ) := Fin k × Fin (k*n)
abbrev Lines (n : ℕ) := Fin n × Fin n

variable {k n : ℕ}

def cell (c : Lines n) (i : Fin k) : Cells k n :=
  (i,⟨c.1.val + i.val*c.2.val,by
    have h := Nat.mul_le_mul_right n (show i.val+1 ≤ k by omega)
    rw [add_mul,one_mul] at h
    have he := Nat.mul_le_mul_left i.val c.2.isLt.le
    omega⟩)

lemma cell_inj (c : Lines n) : Function.Injective (cell (k:=k) c) :=
  fun _ _ h => congrArg Prod.fst h

lemma two_points {c d : Lines n} {i j : Fin k} (h : i ≠ j)
    (hi : cell c i = cell d i) (hj : cell c j = cell d j) : c = d := by
  have he : c.1.val + i.val*c.2.val = d.1.val + i.val*d.2.val :=
    congrArg (fun z : Cells k n => z.2.val) hi
  have hf : c.1.val + j.val*c.2.val = d.1.val + j.val*d.2.val :=
    congrArg (fun z : Cells k n => z.2.val) hj
  have hg : (i.val:ℤ)-(j.val:ℤ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show i.val ≠ j.val from fun he => h (Fin.ext he))
  have hs : (c.2.val:ℤ) = d.2.val := by
    apply mul_left_cancel₀ hg
    zify at he hf
    linear_combination he-hf
  have ht : c.2.val = d.2.val := by exact_mod_cast hs
  rw [ht] at he
  exact Prod.ext (Fin.ext (Nat.add_right_cancel he)) (Fin.ext ht)

def other (c : Lines n) (i : Fin k) := (univ.erase i).image (cell c)

lemma other_size (c : Lines n) (i : Fin k) : (other c i).card = k-1 := by
  rw [other,card_image_of_injective _ (cell_inj c),card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin]

theorem other_disjoint {c d : Lines n} {i j : Fin k}
    (hne : c ≠ d) (he : cell c i = cell d j) :
    Disjoint (other c i) (other d j) := by
  have h : i = j := congrArg Prod.fst he
  subst j
  rw [disjoint_left]
  intro y ha hb
  obtain ⟨a,hs,rfl⟩ := mem_image.mp ha
  obtain ⟨b,_,hb⟩ := mem_image.mp hb
  have hh : b = a := congrArg Prod.fst hb
  subst b
  exact hne (two_points (mem_erase.mp hs).1 hb.symm he)

variable {A R : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype R] [DecidableEq R]

theorem lines [NeZero n] (f : Cells k n × R → (Cells k n → A) → ℝ) :
    ∃ c : Lines n, ∀ (i : Fin k) (u : R) (v : Cells k n → A),
      (n:ℝ)^2 * (given (f (cell c i,u)) (other c i) v - mean (f (cell c i,u)))^2 *
        mass A (k-1) ≤ ∑ j, mean (fun x => f j x ^ 2) := by
  obtain ⟨c,hc⟩ := choice f
    (fun c : Lines n => fun b : Fin k × R => (cell c b.1,b.2))
    (fun c b => other c b.1)
    (fun c b => other_size c b.1)
    (fun c d l m h he => other_disjoint h (congrArg Prod.fst he))
  refine ⟨c,fun i u v => ?_⟩
  simpa only [Lines,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq] using hc (i,u) v

theorem finite_choice [NeZero n] (f : Cells k n × R → (Cells k n → A) → ℝ)
    (E : ℝ) (hb : ∀ j, mean (fun x => f j x ^ 2) ≤ E) :
    ∃ c : Lines n, ∀ (i : Fin k) (u : R) (v : Cells k n → A),
      (n:ℝ) * (given (f (cell c i,u)) (other c i) v - mean (f (cell c i,u)))^2 *
        mass A (k-1) ≤ (k:ℝ)^2 * (Fintype.card R:ℝ) * E := by
  obtain ⟨c,hc⟩ := lines f
  refine ⟨c,fun i u v => ?_⟩
  have hh := (hc i u v).trans (sum_le_sum (g:=fun _ => E) fun j _ => hb j)
  simp only [sum_const,card_univ,nsmul_eq_mul,Cells,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul] at hh
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← mul_le_mul_iff_right₀ hp]
  linarith only [hh]

#print axioms two_points
#print axioms other_disjoint
#print axioms finite_choice
end
end Rectangles.Grid.Fibers
