import BinaryPorts

namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

variable {n R S : ℕ} {u : Position n R S} {g : BitGraph n}
  {r : Bool} {k : ℕ}

lemma pub_sum (l : Lane u g r k) (p : Pair k) :
    pub l p = ∑ e, if (u.slices g).tag e = none ∧
      joins (l.group (g.src e)) (l.group (g.dst e)) p.val.1 p.val.2
        then 1 else 0 := by
  let f (e : g.E) := if joins (l.group (g.src e)) (l.group (g.dst e))
    p.val.1 p.val.2 then 1 else 0
  rw [pub, sum_on (fun e => l.key e = none) (fun e => f e.val)]
  have he (e : (u.slices g).Plain) :
      (if l.key e = none then f e.val else 0) = f e.val := by
    by_cases h : l.group (g.src e.val) = l.group (g.dst e.val)
    · have hh : ¬joins (l.group (g.src e.val)) (l.group (g.dst e.val)) p.val.1 p.val.2 :=
        fun t => joins_ne p.property.ne t h
      simp only [f,ite_eq_right hh,ite_self]
    · simp [Lane.key,h]
  simp_rw [he]
  rw [sum_on (fun e => (u.slices g).tag e = none) f]
  simp only [f,ite_and]

lemma direct_sum {m k : ℕ} (a b : Fin m) (x y : Fin k) (p : Pair m) :
    (∑ z, if joins (a,x) (b,y) (p.val.1,z) (p.val.2,z) then 1 else 0) =
      if (a=b ∨ x=y) ∧ joins a b p.val.1 p.val.2 then 1 else 0 := by
  have he (z : Fin k) :
      joins (a,x) (b,y) (p.val.1,z) (p.val.2,z) ↔
      x=z ∧ ((a=b ∨ x=y) ∧ joins a b p.val.1 p.val.2) := by
    have := p.property
    simp only [joins,Prod.mk.injEq]
    grind
  simp only [he,ite_and,Fintype.sum_ite_eq]

lemma flip_joins {A B : Type} (x y a b : A × B) :
    joins x y a b ↔ joins x.swap y.swap a.swap b.swap := by
  simp [joins]

variable (u g)

lemma pub_row (i : Pair R) :
    pub (alongRows u g) i = ∑ x, directR u g i x := by
  rw [pub_sum]
  simp only [directR,link_sum u g (Or.inl i.property.ne)]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [u.plain_iff]
  exact (direct_sum (u.cell (g.src e)).1 (u.cell (g.dst e)).1
      (u.cell (g.src e)).2 (u.cell (g.dst e)).2 i).symm

lemma pub_col (j : Pair S) :
    pub (alongCols u g) j = ∑ i, directS u g j i := by
  rw [pub_sum]
  simp only [directS,link_sum u g (Or.inr j.property.ne)]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [u.plain_iff]
  conv_lhs => arg 1; lhs; rw [or_comm]
  symm
  trans ∑ z, if joins (u.cell (g.src e)).swap (u.cell (g.dst e)).swap (j.val.1,z)
      (j.val.2,z) then 1 else 0
  · apply sum_congr rfl
    intro z _
    exact if_congr (flip_joins _ _ _ _) rfl rfl
  · exact direct_sum (u.cell (g.src e)).2 (u.cell (g.dst e)).2
      (u.cell (g.src e)).1 (u.cell (g.dst e)).1 j

variable (p : (u.spread g).d.Pages)

theorem row_width (i : Pair R) :
    ((alongRows u g).merged p).width i.val.1 i.val.2 =
      (∑ x, directR u g i x) + ∑ j, first u g p i j := by
  rw [port_width,pub_row,ports_row]

theorem col_width (j : Pair S) :
    ((alongCols u g).merged p).width j.val.1 j.val.2 =
      (∑ i, directS u g j i) + ∑ i, second u g p j i := by
  rw [port_width,pub_col,ports_col]

#print axioms row_width
#print axioms col_width
end
end Rectangles.Grid.Binary
