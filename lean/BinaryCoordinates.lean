import BinaryPairs

/- Relabel the old energy once, independently of the choice of page. -/
namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

section
variable {n R S : ℕ} (u : Position n R S) (g : BitGraph n)

def link (i j : Fin R) (x y : Fin S) := wire g (u.cell.symm (i,x)) (u.cell.symm (j,y))
def directR (p : Pair R) (x : Fin S) := link u g p.val.1 p.val.2 x x
def directS (q : Pair S) (i : Fin R) := link u g i i q.val.1 q.val.2
def diagonal (p : Pair R) (q : Pair S) (s : Bool) :=
  if s then link u g p.val.1 p.val.2 q.val.1 q.val.2
  else link u g p.val.1 p.val.2 q.val.2 q.val.1

def quad {I J : Type} [Fintype I] [Fintype J] (f : I → J → ℕ) :=
  ∑ i, ∑ j, f i j ^ 2

def cross2 := ∑ p, ∑ q, (diagonal u g p q true ^ 2 + diagonal u g p q false ^ 2)

lemma reindex :
    2*g.energy = ∑ i, ∑ j, ∑ x, ∑ y, link u g i j x y ^ 2 := by
  rw [← twice_energy,← u.cell.symm.sum_comp (fun i => ∑ j, wire g i j ^ 2)]
  simp_rw [← u.cell.symm.sum_comp (fun j => wire g _ j ^ 2),Fintype.sum_prod_type,link]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

lemma link_swap (i j : Fin R) (x y : Fin S) : link u g i j x y = link u g j i y x :=
  wire_swap g _ _

lemma within_rows :
    (∑ i, ∑ x, ∑ y, link u g i i x y ^ 2) = 2*quad (directS u g) := by
  conv_rhs => rw [quad,sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [all_pairs]
  have hi (x : Fin S) : link u g i i x x = 0 := by simp [link,wire]
  simp only [hi,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,zero_add,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [link_swap u g i i p.val.2,← two_mul]
  rfl

lemma across_rows (p : Pair R) :
    (∑ x, ∑ y, link u g p.val.1 p.val.2 x y ^ 2) +
      (∑ x, ∑ y, link u g p.val.2 p.val.1 x y ^ 2) =
    2*((∑ x, directR u g p x ^ 2) +
      ∑ q, (diagonal u g p q true ^ 2 + diagonal u g p q false ^ 2)) := by
  conv_lhs => rhs; rw [sum_comm]
  simp_rw [link_swap u g p.val.2 p.val.1]
  rw [← two_mul,all_pairs]
  rfl

theorem grid_energy :
    g.energy = quad (directR u g) + quad (directS u g) + cross2 u g := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [reindex u,all_pairs,within_rows]
  simp_rw [fun p : Pair R => across_rows u g p,← mul_sum,sum_add_distrib]
  simp only [quad,cross2,sum_add_distrib]
  ring

lemma link_sum {i j : Fin R} {x y : Fin S} (h : i ≠ j ∨ x ≠ y) :
    link u g i j x y = ∑ e, if joins (u.cell (g.src e)) (u.cell (g.dst e)) (i,x) (j,y)
      then 1 else 0 := by
  have hn : u.cell.symm (i,x) ≠ u.cell.symm (j,y) := by
    intro he
    have := u.cell.symm.injective he
    simp only [Prod.mk.injEq] at this
    tauto
  rw [link,wire,ite_eq_right hn,width_sum]
  simp only [joins,Equiv.eq_symm_apply]

lemma tag_iff (e : g.E) (p : Pair R) (q : Pair S) (s : Bool) :
    (u.slices g).tag e = some ((p.val,q.val),s) ↔
      joins (u.cell (g.src e)) (u.cell (g.dst e))
        (p.val.1,if s then q.val.1 else q.val.2)
        (p.val.2,if s then q.val.2 else q.val.1) := by
  change u.cut g e = _ ↔ _
  unfold Position.cut Position.rows Position.cols
  obtain ⟨⟨a,b⟩,hp⟩ := p
  obtain ⟨⟨i,j⟩,hq⟩ := q
  change a < b at hp
  change i < j at hq
  generalize u.cell (g.src e) = v
  generalize u.cell (g.dst e) = w
  rcases v with ⟨v,x⟩
  rcases w with ⟨w,y⟩
  dsimp only
  by_cases h : v=w ∨ x=y
  · rw [ite_eq_left h]
    cases s <;> simp [joins] <;> grind
  rw [ite_eq_right h]
  rcases lt_or_gt_of_ne (not_or.mp h).1 with hv|hv <;>
    rcases lt_or_gt_of_ne (not_or.mp h).2 with hx|hx <;>
    cases s <;>
    simp [hv,hx,not_lt.mpr hv.le,not_lt.mpr hx.le,hv.le,hx.le,joins] <;> grind

theorem diagonal_eq (p : Pair R) (q : Pair S) (s : Bool) :
    (u.slices g).length (p.val,q.val) s = diagonal u g p q s := by
  rw [Slices.length,Fintype.card_subtype,card_filter]
  change (∑ e, if (u.slices g).tag e = some ((p.val,q.val),s) then 1 else 0) = _
  cases s <;> simp only [diagonal,Bool.false_eq_true,ite_false,ite_true,
    link_sum u g (Or.inl p.property.ne),tag_iff]
end

#print axioms grid_energy
#print axioms diagonal_eq
end
end Rectangles.Grid.Binary
