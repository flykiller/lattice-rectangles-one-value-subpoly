import Slices

/- A geometric rectangle is indexed by two row numbers and two column
   numbers. The larger tag space is harmless because empty classes use
   zero slices. A diagonal is positive when the orders agree. -/
namespace Rectangles.Grid
open Finset
open scoped Classical
noncomputable section

abbrev CellTag (R S : ℕ) := (Fin R × Fin R) × (Fin S × Fin S)

structure Position (n R S : ℕ) where
  cell : Fin n ≃ Fin R × Fin S
  cap : ℕ
  positive : 0 < cap

namespace Position
variable {n R S : ℕ} (u : Position n R S) (g : BitGraph n)

def rows (i : Fin n) := (u.cell i).1
def cols (i : Fin n) := (u.cell i).2

def cut (e : g.E) : Option (CellTag R S × Bool) :=
  let a := u.rows (g.src e)
  let b := u.rows (g.dst e)
  let x := u.cols (g.src e)
  let y := u.cols (g.dst e)
  if a=b ∨ x=y then none
  else some (((min a b,max a b),(min x y,max x y)),decide ((a<b) ↔ (x<y)))

def slices : Slices g.E (CellTag R S) := ⟨u.cut g,u.cap,u.positive⟩

def spread : Spread g.tensor where
  d := (u.slices g).lib
  P := (u.slices g).Plain → Bool
  join := (u.slices g).join
  pick i j := (decide (u.rows i=j.1.1.1),decide (u.rows i=j.1.1.1))

lemma plain_iff (e : g.E) :
    (u.slices g).tag e = none ↔
      u.rows (g.src e) = u.rows (g.dst e) ∨ u.cols (g.src e) = u.cols (g.dst e) := by
  simp [slices,cut]
  tauto

lemma placed (e : g.E) (i : Fin n) (hi : i=g.src e ∨ i=g.dst e)
    (t : CellTag R S) (s : Bool) (hc : (u.slices g).tag e = some (t,s)) :
    if u.rows i=t.1.1 then
      u.cols i = if s then t.2.1 else t.2.2
    else u.rows i=t.1.2 ∧ u.cols i = if s then t.2.2 else t.2.1 := by
  change u.cut g e = some (t,s) at hc
  unfold cut at hc
  dsimp only at hc
  by_cases h : u.rows (g.src e)=u.rows (g.dst e) ∨ u.cols (g.src e)=u.cols (g.dst e)
  · simp [h] at hc
  rw [ite_eq_right h,Option.some.injEq,Prod.mk.injEq] at hc
  rcases hc with ⟨rfl,rfl⟩
  rcases lt_or_gt_of_ne (not_or.mp h).1 with a|a <;>
    rcases lt_or_gt_of_ne (not_or.mp h).2 with b|b <;>
    rcases hi with rfl|rfl <;>
    simp [a,b,a.le,b.le,
      not_lt.mpr a.le,not_lt.mpr b.le,a.ne']

#print axioms placed
end Position
end
end Rectangles.Grid
