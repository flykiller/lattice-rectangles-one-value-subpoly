import UnitValue
import Infinity

namespace Rectangles.Grid
open Finset
noncomputable section

lemma multiplicity_perm {x y : List ℕ} (h : x.Perm y) :
    multiplicity x = multiplicity y := by
  induction h with
  | nil => rfl
  | cons i hp ih => rw [multiplicity,multiplicity,hp.count_eq,ih]
  | swap i j l =>
    by_cases h : i = j
    · subst j; rfl
    simp only [multiplicity,List.count_cons_of_ne h,List.count_cons_of_ne (Ne.symm h)]
    ac_rfl
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

variable {N h k : ℕ}

def weight (h : ℕ) (y : List ℕ) := (h.factorial:ℚ) / multiplicity y

def piece (h : ℕ) (x y : List ℕ) (t s : Bag (Fin N)) (r : ℕ) :=
  weight h y / fac t * component x y t s r

theorem piece_total (x y : List ℕ) (t s : Bag (Fin N))
    (hx : height energy x = h) (hy : height energy y = h)
    (ht : mass size t = k) (hs : mass size s = k) :
    (∑ r ∈ range (2*(h+k)+1), piece h x y t s r) =
    if x.Perm y ∧ t=s then (h.factorial:ℚ) else 0 := by
  unfold piece
  rw [← mul_sum,sum_component x y t s hx hy ht hs,vacuum]
  by_cases hp : x.Perm y
  · rw [ite_eq_left hp,multiplicity_perm hp,weight]
    by_cases hst : t=s
    · rw [ite_eq_left hst,ite_eq_left ⟨hp,hst⟩]
      have h₁ : (multiplicity y:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (multiplicity_pos y).ne'
      have h₂ := (fac_pos t).ne'
      rw [div_div,div_mul_cancel₀ _ (mul_ne_zero h₁ h₂)]
    · simp [hst]
  · simp [hp]

def first (h : ℕ) (x : List ℕ) (t s : Bag (Fin N)) (j n : ℕ) :=
  (fac t)⁻¹ * dress x (fun p => flow p t s * coord (height energy p + h) j n)

def second (h : ℕ) (y : List ℕ) (t s : Bag (Fin N)) :=
  weight h y * (flow y t s / fac t)

lemma first_vanish {x : List ℕ} (hx : height energy x = h)
    (t s : Bag (Fin N)) {j n : ℕ} (hz : j < n ∨ 2*h+n < j) : first h x t s j n = 0 := by
  have hh : dress x (fun p => flow p t s * coord (height energy p + h) j n) = dress x 0 := by
    apply dress_congr
    intro p hp
    rw [coord_vanish (by omega),mul_zero]
    rfl
  rw [first,hh,show dress x 0 = 0 from (dressMap x).map_zero,mul_zero]

#print axioms piece_total
end
end Rectangles.Grid
