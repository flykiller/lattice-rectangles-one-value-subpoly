import Axis
import BitGraph

namespace Rectangles.Grid
open Finset
open scoped Classical
noncomputable section

/-- An item is external if its key is none. Items with a key in G are
    grouped with their sole owner. -/
def splitPrivate {E G : Type} (key : E → Option G) :
    ((At key none → Bool) × ((g : G) → At key (some g) → Bool)) ≃ (E → Bool) :=
  let v : ((At key none → Bool) × ((g : G) → At key (some g) → Bool)) ≃
      ((t : Option G) → At key t → Bool) :=
    { toFun := fun x t => match t with | none => x.1 | some g => x.2 g
      invFun := fun f => (f none,fun g => f (some g))
      left_inv := fun _ => rfl
      right_inv := by
        intro f
        funext g
        cases g <;> rfl }
  v.trans (buckets key).symm

theorem private_at {E G : Type} (key : E → Option G)
    (x : At key none → Bool) (a : (g : G) → At key (some g) → Bool)
    (g : G) (e : At key (some g)) : splitPrivate key (x,a) e.val = a g e := by
  let f : (t : Option G) → At key t → Bool := fun t =>
    match t with | none => x | some j => a j
  exact congrFun (congrFun ((buckets key).apply_symm_apply f) (some g)) e

theorem public_at {E G : Type} (key : E → Option G)
    (x : At key none → Bool) (a : (g : G) → At key (some g) → Bool)
    (e : At key none) : splitPrivate key (x,a) e.val = x e := by
  let f : (t : Option G) → At key t → Bool := fun t =>
    match t with | none => x | some j => a j
  exact congrFun (congrFun ((buckets key).apply_symm_apply f) none) e

namespace Boxes
variable (d : Boxes)

abbrev Alpha (j : d.J) := d.A j × d.B j
abbrev Beta (j : d.J) := d.B j × d.A j

/-- The order on the second side is reversed in both orientations. -/
def joinEnds (row : Bool) :
    ((∀ j, d.Alpha j) × (∀ j, d.Beta j)) ≃ (d.Side × d.Side) where
  toFun x := (fun j => ((x.1 j).1, if row then (x.1 j).2 else (x.2 j).1),
              fun j => ((x.2 j).2, if row then (x.2 j).1 else (x.1 j).2))
  invFun x := (fun j => ((x.1 j).1,if row then (x.1 j).2 else (x.2 j).2),
               fun j => (if row then (x.2 j).2 else (x.1 j).2,(x.2 j).1))
  left_inv := by intro x; cases row <;> rfl
  right_inv := by intro x; cases row <;> rfl

variable {G : Type} (src dst : d.J → G)

abbrev Half (g : G) :=
  ((j : At src g) → d.Alpha j.val) × ((j : At dst g) → d.Beta j.val)

def allEnds : ((g : G) → d.Half src dst g) ≃ ((∀ j, d.Alpha j) × (∀ j, d.Beta j)) where
  toFun x := (fun j => (x (src j)).1 ⟨j,rfl⟩,fun j => (x (dst j)).2 ⟨j,rfl⟩)
  invFun u g := (fun j => u.1 j.val, fun j => u.2 j.val)
  left_inv := by
    intro x
    funext g
    apply Prod.ext
    · funext j
      obtain ⟨j,rfl⟩ := j
      rfl
    · funext j
      obtain ⟨j,rfl⟩ := j
      rfl
  right_inv _ := rfl

def gather {P F : Type} (row : Bool) (A : G → Type)
    (pieces : F × ((g : G) → A g) ≃ P) :
    (F × ((g : G) → A g × d.Half src dst g)) ≃ (P × d.Side × d.Side) :=
  let combine : (F × ((g : G) → A g × d.Half src dst g)) ≃
      ((F × ((g : G) → A g)) × ((g : G) → d.Half src dst g)) :=
    { toFun := fun x => ((x.1,fun i => (x.2 i).1),fun i => (x.2 i).2)
      invFun := fun x => (x.1.1,fun i => (x.1.2 i,x.2 i))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  combine.trans (Equiv.prodCongr pieces ((d.allEnds src dst).trans (d.joinEnds row)))

#print axioms private_at
#print axioms public_at
#print axioms gather
end Boxes
end
end Rectangles.Grid
