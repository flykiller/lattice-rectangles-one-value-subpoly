import Position
import Sides

namespace Rectangles.Grid
open Finset
open scoped Classical
noncomputable section

variable {n R S : ℕ} (u : Position n R S) (g : BitGraph n)

/-- Ownership of the two ends of each transformed rectangle. -/
structure Lane (byRow : Bool) (k : ℕ) where
  group : Fin n → Fin k
  start : CellTag R S → Fin k
  finish : CellTag R S → Fin k
  hits : ∀ (e : g.E) (i : Fin n), i=g.src e ∨ i=g.dst e →
    ∀ t s, (u.slices g).tag e = some (t,s) →
      group i = if u.rows i=t.1.1 then
        (if byRow || s then start t else finish t)
      else (if byRow || s then finish t else start t)

def alongRows : Lane u g true R where
  group := u.rows
  start t := t.1.1
  finish t := t.1.2
  hits e i hi t s hc := by
    have h := u.placed g e i hi t s hc
    by_cases hr : u.rows i=t.1.1
    · simp [hr]
    · rw [ite_eq_right hr] at h
      simpa only [ite_eq_right hr,Bool.true_or,ite_true] using h.1

def alongCols : Lane u g false S where
  group := u.cols
  start t := t.2.1
  finish t := t.2.2
  hits e i hi t s hc := by
    have h := u.placed g e i hi t s hc
    by_cases hr : u.rows i=t.1.1
    · rw [ite_eq_left hr] at h
      simpa only [ite_eq_left hr,Bool.false_or] using h
    · rw [ite_eq_right hr] at h
      cases s <;> simpa [hr] using h.2

namespace Lane
variable {u g} {r : Bool} {k : ℕ} (l : Lane u g r k)

def key (e : (u.slices g).Plain) :=
  if l.group (g.src e.val)=l.group (g.dst e.val) then
    some (l.group (g.src e.val)) else none

abbrev Pub := At l.key none
abbrev Local (i : Fin k) := At l.key (some i) → Bool
def src (j : (u.slices g).J) := l.start j.1
def dst (j : (u.slices g).J) := l.finish j.1

abbrev Inside (i : Fin k) := l.Local i × (u.spread g).d.Half l.src l.dst i
abbrev All := ∀ i, l.Inside i

def route : ((l.Pub → Bool) × l.All) ≃ (u.spread g).Open :=
  (u.spread g).d.gather l.src l.dst r l.Local (splitPrivate l.key)

theorem oneEnd (p : l.Pub → Bool) (a : l.All) (j : (u.slices g).J) :
    (u.spread g).firstEnd r (l.route (p,a)) j = (a (l.src j)).2.1 ⟨j,rfl⟩ := by
  cases r <;> rfl

theorem otherEnd (p : l.Pub → Bool) (a : l.All) (j : (u.slices g).J) :
    (u.spread g).secondEnd r (l.route (p,a)) j = (a (l.dst j)).2.2 ⟨j,rfl⟩ := by
  cases r <;> rfl

/-- Agreement on the public bits whose edge touches the group. -/
def matchesAt (i : Fin k) (p q : l.Pub → Bool) :=
  ∀ e : l.Pub, i=l.group (g.src e.val.val) ∨ i=l.group (g.dst e.val.val) → p e=q e

theorem plain_at (i : Fin n) (p q : l.Pub → Bool) (a b : l.All)
    (h : a (l.group i)=b (l.group i)) (hp : l.matchesAt (l.group i) p q)
    (e : (u.slices g).Plain) (hi : i=g.src e.val ∨ i=g.dst e.val) :
    (l.route (p,a)).1 e = (l.route (q,b)).1 e := by
  change splitPrivate l.key (p,fun j => (a j).1) e =
    splitPrivate l.key (q,fun j => (b j).1) e
  by_cases he : l.group (g.src e.val)=l.group (g.dst e.val)
  · have hh : l.key e = some (l.group i) := by
      rcases hi with rfl|rfl <;> simp [key,he]
    let w : At l.key (some (l.group i)) := ⟨e,hh⟩
    exact (private_at l.key p (fun j => (a j).1) _ w).trans
      ((congrFun (congrArg Prod.fst h) w).trans (private_at l.key q
        (fun j => (b j).1) _ w).symm)
  · let w : l.Pub := ⟨e,by simp [key,he]⟩
    apply (public_at l.key p (fun j => (a j).1) w).trans
    apply Eq.trans _ (public_at l.key q (fun j => (b j).1) w).symm
    exact hp w (hi.imp (congrArg l.group) (congrArg l.group))

#print axioms oneEnd
#print axioms plain_at
end Lane
end
end Rectangles.Grid
