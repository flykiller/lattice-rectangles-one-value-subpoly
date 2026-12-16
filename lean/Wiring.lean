import BitGraph

/- Wires and local views at the vertices. Entries of a basis tensor are
   tested on independent words at the two ends of each wire. -/
namespace Rectangles.Grid
open Finset
open scoped Classical
noncomputable section

structure Wiring (n : ℕ) where
  E : Type
  [fe : Fintype E]
  [de : DecidableEq E]
  src : E → Fin n
  dst : E → Fin n

attribute [instance] Wiring.fe Wiring.de

namespace Wiring
variable {n : ℕ} (d : Wiring n)

def here (i : Fin n) (e : d.E) := i = d.src e ∨ i = d.dst e
abbrev Pin (i : Fin n) := {e : d.E // d.here i e}
abbrev View (i : Fin n) := d.Pin i → Bool
abbrev Row := ∀ i, d.View i

def observe (x : d.E → Bool) : d.Row := fun _ e => x e.val

def extend (i : Fin n) (x : d.View i) : d.E → Bool :=
  fun e => if h : d.here i e then x ⟨e,h⟩ else false

theorem on_pin (i : Fin n) (x : d.View i) (e : d.Pin i) :
    d.extend i x e.val = x e := by
  rw [extend,dite_eq_left e.property]

/-- Endpoints can be read in either order. The definition also covers loops. -/
def matchesAll (x : d.Row) : Prop :=
  ∀ (i k : Fin n) (e : d.E) (hi : d.here i e) (hk : d.here k e),
    x i ⟨e,hi⟩ = x k ⟨e,hk⟩

def entry (x : d.Row) : ℚ := if d.matchesAll x then 1 else 0

def recover (x : d.Row) (e : d.E) := x (d.src e) ⟨e,Or.inl rfl⟩

theorem recover_observe (x : d.E → Bool) : d.recover (d.observe x) = x := rfl

theorem observe_recover (x : d.Row) (h : d.matchesAll x) :
    d.observe (d.recover x) = x := by
  funext i e
  exact h _ _ e.val (Or.inl rfl) e.property

theorem indicator (x : d.Row) :
    d.entry x = ∑ z : d.E → Bool, if d.observe z = x then (1:ℚ) else 0 := by
  rw [sum_eq_single (d.recover x)]
  · by_cases h : d.matchesAll x
    · simp [entry,h,d.observe_recover x h]
    · have h' : d.observe (d.recover x) ≠ x := by
        intro he
        apply h
        rw [← he]
        exact fun _ _ _ _ _ => rfl
      simp [entry,h,h']
  · intro y _ hne
    apply ite_eq_right
    intro he
    apply hne
    rw [← he,d.recover_observe]
  · simp

theorem read_entry (f : d.Row → ℚ) :
    ∑ x, d.entry x * f x = ∑ y, f (d.observe y) := by
  simp_rw [indicator,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp

#print axioms indicator
#print axioms read_entry
end Wiring

namespace BitGraph
variable {n : ℕ} (g : BitGraph n)

def wires : Wiring n where
  E := g.E
  src := g.src
  dst := g.dst

def atView (i : Fin n) (x : g.wires.View i) := g.table i (g.wires.extend i x)

theorem read_atView (x : g.E → Bool) (i : Fin n) :
    g.atView i (g.wires.observe x i) = g.table i x := by
  apply g.own
  intro e h
  exact g.wires.on_pin i (g.wires.observe x i) ⟨e,h⟩

theorem basis_sum :
    ∑ x : g.wires.Row, g.wires.entry x * ∏ i, g.atView i (x i) = g.value := by
  rw [g.wires.read_entry (fun x => ∏ i, g.atView i (x i)), g.sum_table]
  exact sum_congr rfl fun y _ => prod_congr rfl fun i _ => g.read_atView y i

#print axioms basis_sum
end BitGraph
end
end Rectangles.Grid
