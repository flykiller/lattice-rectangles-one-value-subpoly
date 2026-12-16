import LaneRead
import GridStep

namespace Rectangles.Grid.Lane
open Finset
open scoped Classical
noncomputable section

variable {n R S : ℕ} {u : Position n R S} {g : BitGraph n}
  {r : Bool} {k : ℕ} (l : Lane u g r k)

def empty (x : Fin k) : l.Inside x :=
  (fun _ => false,
   fun _ => (⟨0,Nat.two_pow_pos _⟩,⟨0,Nat.two_pow_pos _⟩),
   fun _ => (⟨0,Nat.two_pow_pos _⟩,⟨0,Nat.two_pow_pos _⟩))

def axis : Axis (u.spread g) r where
  G := Fin k
  group := l.group
  src := l.src
  dst := l.dst
  Plain := l.Pub → Bool
  Inner := l.Inside
  blank := l.empty
  unpack := l.route
  old_at i p a b h := l.read_ext i p p a b h (fun _ _ => rfl)
  first_at j p a b h := (l.oneEnd p a j).trans
    ((congrArg (fun z : l.Inside (l.src j) => z.2.1 ⟨j,rfl⟩) h).trans (l.oneEnd p b j).symm)
  second_at j p a b h := (l.otherEnd p a j).trans
    ((congrArg (fun z : l.Inside (l.dst j) => z.2.2 ⟨j,rfl⟩) h).trans (l.otherEnd p b j).symm)

variable (page : (u.spread g).d.Pages)

def bits (_l : Lane u g r k) (page : (u.spread g).d.Pages) (j : (u.slices g).J) : ℕ :=
  portBits (fun j : (u.slices g).J => (u.slices g).width j true)
    (fun j => (u.slices g).width j false) r page j

abbrev Port := Σ j : (u.slices g).J, Fin (l.bits page j)
abbrev NewEdge := l.Port page ⊕ l.Pub

def fromEdge : l.NewEdge page → Fin k
  | .inl a => l.src a.1
  | .inr e => l.group (g.src e.val.val)

def toEdge : l.NewEdge page → Fin k
  | .inl a => l.dst a.1
  | .inr e => l.group (g.dst e.val.val)

def input : (l.NewEdge page → Bool) ≃ (l.axis.child page).X :=
  let v : (l.NewEdge page → Bool) ≃ ((l.Port page → Bool) × (l.Pub → Bool)) :=
    { toFun := fun x => (fun e => x (.inl e),fun e => x (.inr e))
      invFun := fun x => Sum.elim x.1 x.2
      left_inv := by intro x; funext e; cases e <;> rfl
      right_inv := fun _ => rfl }
  v.trans (Equiv.prodCongr (encodeBits _ (l.bits page)) (Equiv.refl _))

theorem input_port (a b : l.NewEdge page → Bool) (x : Fin k)
    (ha : ∀ e, x=l.fromEdge page e ∨ x=l.toEdge page e → a e=b e)
    (j : (u.slices g).J) (hj : x=l.src j ∨ x=l.dst j) :
    (l.input page a).1 j = (l.input page b).1 j :=
  encodeBits_at (u.slices g).J (l.bits page) (fun e => a (.inl e)) (fun e => b (.inl e))
    j (fun z => ha (.inl ⟨j,z⟩) hj)

theorem input_at (a b : l.NewEdge page → Bool) (x : Fin k)
    (ha : ∀ e, x=l.fromEdge page e ∨ x=l.toEdge page e → a e=b e) :
    l.axis.feed page x (l.input page a) = l.axis.feed page x (l.input page b) := by
  funext z
  let c : l.All := Function.update l.empty x z
  let p : l.Pub → Bool := (l.input page a).2
  let q : l.Pub → Bool := (l.input page b).2
  have hp : l.matchesAt x p q := fun e h => ha (.inr e) h
  change l.axis.localArgs page x (l.input page a).1 (l.route (p,c)) =
    l.axis.localArgs page x (l.input page b).1 (l.route (q,c))
  refine Prod.ext (funext fun v => ?_) (Prod.ext (funext fun j => Prod.ext ?_ ?_)
    (funext fun j => Prod.ext ?_ ?_))
  · have hh : l.group v.val = x := v.property
    apply l.read_ext v.val p q c c rfl
    rwa [hh]
  · exact (l.oneEnd p c j.val).trans (l.oneEnd q c j.val).symm
  · exact l.input_port page a b x ha j.val (Or.inl j.property.symm)
  · exact (l.otherEnd p c j.val).trans (l.otherEnd q c j.val).symm
  · exact l.input_port page a b x ha j.val (Or.inr j.property.symm)

def merged : BitGraph k where
  E := l.NewEdge page
  src := l.fromEdge page
  dst := l.toEdge page
  table i a := (l.axis.child page).table i (l.axis.feed page i (l.input page a))
  own i a b h := congrArg _ (l.input_at page a b i h)

theorem merged_value :
    (l.merged page).value = (u.spread g).atPage page := by
  rw [← l.axis.child_value page,BitGraph.sum_table]
  exact (l.input page).sum_comp (l.axis.child page).eval

#print axioms input_at
#print axioms merged_value
end
end Rectangles.Grid.Lane
