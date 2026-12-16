import RawBoard

/- In zero-based numbering keep column 2r separate. Pair the other
   columns as (0,1), (2,3), ..., (2r-2,2r-1). -/
namespace Rectangles.Grid.Fold
open Finset Rectangles.Compact Rectangles.Compact.Boundary Rectangles.Compact.Network
open scoped Classical
noncomputable section

def regular {r : ℕ} (u : Fin r) (s : Fin 2) : Fin (2*r+1) :=
  ⟨2*u.val+s.val,by omega⟩

def col (r : ℕ) : Option (Fin r × Fin 2) ≃ Fin (2*r+1) where
  toFun
    | none => Fin.last (2*r)
    | some a => regular a.1 a.2
  invFun j := if h : j.val < 2*r then
      some (⟨j.val/2,by omega⟩,⟨j.val%2,by omega⟩) else none
  left_inv := by
    rintro (_|⟨u,s⟩)
    · simp
    · have h : (regular u s).val < 2*r := by change 2*u.val+s.val < 2*r; omega
      simp only [dite_eq_left h]
      simp only [Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,regular]
      omega
  right_inv := by
    intro j
    by_cases h : j.val < 2*r
    · simp only [dite_eq_left h,regular,Fin.ext_iff]
      omega
    · simp only [dite_eq_right h,Fin.ext_iff,Fin.val_last]
      omega

abbrev Off (r : ℕ) := {e : Fin r × Fin r // e.1 ≠ e.2}
abbrev Letter (r b : ℕ) := Band (width r b)
abbrev Last (r b : ℕ) := Fin r → Letter r b
abbrev Inner (r b : ℕ) := Fin 2 → Letter r b
abbrev Outer (r b : ℕ) := Off r → Inner r b
abbrev Towers (r b : ℕ) := Fin (2*r+1) → Line r (width r b)

variable {r b : ℕ}

def item (o : Outer r b) (d : Fin r → Inner r b) (i j : Fin r) (s : Fin 2) :=
  if h : i=j then d i s else o ⟨(i,j),h⟩ s

def assemble (z : Last r b) (o : Outer r b) (d : Fin r → Inner r b) : Towers r b :=
  fun c i => match (col r).symm c with
    | none => z i
    | some (j,s) => item o d i j s

lemma last (z : Last r b) (o : Outer r b) (d : Fin r → Inner r b) :
    assemble z o d (Fin.last (2*r)) = z := by
  change assemble z o d (col r none) = _
  funext i
  simp [assemble]

lemma entry (z : Last r b) (o : Outer r b) (d : Fin r → Inner r b)
    (i j : Fin r) (s : Fin 2) :
    assemble z o d (regular j s) i = item o d i j s := by
  change assemble z o d (col r (some (j,s))) i = _
  simp [assemble]

def boxes (r b : ℕ) : (Last r b × Outer r b × (Fin r → Inner r b)) ≃ Towers r b where
  toFun a := assemble a.1 a.2.1 a.2.2
  invFun t := (t (Fin.last (2*r)), fun e s => t (regular e.val.2 s) e.val.1,
    fun i s => t (regular i s) i)
  left_inv := by
    rintro ⟨z,o,d⟩
    refine Prod.ext (last z o d) (Prod.ext ?_ ?_)
    · funext e s
      simp only [entry,item,dite_eq_right e.property]
    · funext i s
      simp [entry,item]
  right_inv := by
    intro t
    funext j i
    obtain ⟨a,rfl⟩ := (col r).surjective j
    cases a with
    | none =>
      change assemble _ _ _ (Fin.last (2*r)) i = _
      rw [last]
      rfl
    | some a =>
      rcases a with ⟨j,s⟩
      change assemble _ _ _ (regular j s) i = _
      rw [entry,item]
      split
      next h => subst j; rfl
      rfl

theorem col_prod (f : Fin (2*r+1) → ℚ) :
    ∏ j, f j = f (Fin.last (2*r)) * ∏ i : Fin r, ∏ s : Fin 2, f (regular i s) := by
  rw [← (col r).prod_comp f,Fintype.prod_option,Fintype.prod_prod_type]
  rfl

#print axioms boxes
#print axioms col_prod
end
end Rectangles.Grid.Fold
