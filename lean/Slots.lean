import Wiring

/- Place the old bits into a stack of demand graphs, possibly in different
   vertex orders. Unused slots receive zero at both ends. -/
namespace Rectangles.Grid
open Finset
open scoped Classical
noncomputable section

structure Slots {n : ℕ} (a d : Wiring n) where
  J : Type
  [fj : Fintype J]
  [dj : DecidableEq J]
  perm : J → Equiv.Perm (Fin n)
  addr : a.E ↪ J × d.E
  placed : ∀ i e, a.here i e ↔ d.here ((perm (addr e).1).symm i) (addr e).2

attribute [instance] Slots.fj Slots.dj

namespace Slots
variable {n : ℕ} {a d : Wiring n} (s : Slots a d)

/-- An unoccupied slot, including any padding bit, always reads false. -/
def bit (z : a.E → Bool) (j : s.J) (k : d.E) : Bool :=
  decide (∃ e, s.addr e = (j,k) ∧ z e = true)

theorem at_bit (z : a.E → Bool) (e : a.E) :
    s.bit z (s.addr e).1 (s.addr e).2 = z e := by
  apply Bool.eq_iff_iff.mpr
  rw [bit,decide_eq_true_iff]
  constructor
  · rintro ⟨e',h,he⟩
    have hh : e' = e := s.addr.injective h
    rwa [hh] at he
  · exact fun h => ⟨e,rfl,h⟩

def row (x : a.Row) (j : s.J) : d.Row :=
  fun i k => s.bit (a.extend (s.perm j i) (x (s.perm j i))) j k.val

theorem at_row (x : a.Row) (e : a.E) (i : Fin n) (h : a.here i e) :
    s.row x (s.addr e).1 ((s.perm (s.addr e).1).symm i)
      ⟨(s.addr e).2,(s.placed i e).mp h⟩ = x i ⟨e,h⟩ := by
  simp only [row,at_bit]
  refine Eq.trans (congrArg (fun v => a.extend v (x v) e)
    ((s.perm (s.addr e).1).apply_symm_apply i)) ?_
  exact a.on_pin i (x i) ⟨e,h⟩

theorem copies_match (x : a.Row) :
    a.matchesAll x ↔ ∀ j, d.matchesAll (s.row x j) := by
  constructor
  · intro hx j u v k hu hv
    unfold row bit
    apply decide_eq_decide.mpr
    have h : ∀ e, s.addr e = (j,k) →
        a.extend (s.perm j u) (x (s.perm j u)) e =
          a.extend (s.perm j v) (x (s.perm j v)) e := by
      intro e he
      have h₁ : a.here (s.perm j u) e :=
        (s.placed _ _).mpr (by simpa only [he,Equiv.symm_apply_apply] using hu)
      have h₂ : a.here (s.perm j v) e :=
        (s.placed _ _).mpr (by simpa only [he,Equiv.symm_apply_apply] using hv)
      rw [a.on_pin _ _ ⟨e,h₁⟩,a.on_pin _ _ ⟨e,h₂⟩]
      exact hx _ _ _ h₁ h₂
    exact exists_congr fun e => and_congr_right fun he => by rw [h e he]
  · intro hx i k e hi hk
    rw [← s.at_row x e i hi,← s.at_row x e k hk]
    exact hx _ _ _ _ _ _

theorem product_entry (x : a.Row) :
    ∏ j, d.entry (s.row x j) = a.entry x := by
  simp only [Wiring.entry,Fintype.prod_ite_zero,prod_const_one,s.copies_match x]

#print axioms at_bit
#print axioms copies_match
#print axioms product_entry
end Slots
end
end Rectangles.Grid
