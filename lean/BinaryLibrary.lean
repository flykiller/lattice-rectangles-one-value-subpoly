import BinaryPlan

namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

def specialise {F : ℕ → Sort*} {N : ℕ} (a : F N) (f : ∀ n, F n) (n : ℕ) : F n :=
  if h : N=n then Eq.ndrec (motive:=F) a h else f n

lemma specialise_here {F : ℕ → Sort*} {N : ℕ} (a : F N) (f : ∀ n, F n) :
    specialise a f N = a := by simp [specialise]

namespace Book
variable {m : ℕ} (b : Book m) (g : BitGraph (2^m))

def candidate (hg : Loopless g) (B : Maximum g) : Template g :=
  ⟨_,(b.byProfile B.profile).cert,assignments hg B (b.byProfile B.profile)⟩

def menu : List (Template g) :=
  if h : Loopless g ∧ Nonempty g.E then
    [b.candidate g h.1 (@maximum _ g h.1 h.2)]
  else []

def library : Library where
  candidates := specialise (F:=fun n => ∀ g : BitGraph n, List (Template g))
    (b.menu) (fun _ _ => [])
  order := specialise (F:=fun n => ∀ g : BitGraph n, g.MergeTree univ)
    (plan b.block) (fun _ _ => (BitGraph.MergeTree.exists_order _).some)

theorem at_cube : b.library.order (2^m) g = plan b.block g := by
  rw [library]
  dsimp only
  rw [specialise_here]

theorem at_graph :
    b.library.apply (2^m) g = Template.first g (plan b.block) (b.menu g) := by
  rw [Library.apply,library]
  dsimp only
  rw [specialise_here,specialise_here]

theorem convert (hg : Loopless g) [Nonempty g.E] :
    let B := maximum g hg
    let f := b.byProfile B.profile
    b.library.apply (2^m) g =
      (∑ a : Choice B f, (plan b.block (converted hg B f a)).solve) /
        (expanded hg B f).scale := by
  dsimp only
  rw [at_graph,menu,dite_eq_left (show Loopless g ∧ Nonempty g.E from ⟨hg,inferInstance⟩)]
  rw [Template.first]
  split
  · rfl
  next h => exact (h (b.byProfile (maximum g hg).profile).test).elim

theorem scalar [IsEmpty g.E] :
    b.library.apply (2^m) g = (plan b.block g).solve := by
  rw [at_graph,menu,dite_eq_right (by rintro ⟨_,⟨a⟩⟩; exact isEmptyElim a)]
  rfl

#print axioms convert
#print axioms scalar
end Book
end
end Rectangles.Grid.Binary
