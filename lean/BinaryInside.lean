import BinaryTouched

namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

variable {N R S k : ℕ} {u : Position N R S} {g : BitGraph N} {r : Bool}

def halfBits (w : Slices g.E (CellTag R S)) (f : CellTag R S → Fin k) (i : Fin k) :=
  ∑ j : At (fun a : w.J => f a.1) i, (w.width j.val true + w.width j.val false)

lemma half_sum (w : Slices g.E (CellTag R S)) (f : CellTag R S → Fin k) (i : Fin k) :
    halfBits (g:=g) w f i = ∑ t, if f t=i then w.length t true+w.length t false else 0 := by
  rw [halfBits,sum_on (fun a : w.J => f a.1=i) (fun j => w.width j true+w.width j false),
    Fintype.sum_sigma]
  apply sum_congr rfl
  intro t _
  dsimp only
  by_cases h : f t=i
  · simp only [ite_eq_left h,sum_add_distrib,w.total_width]
  · simp only [ite_eq_right h,sum_const_zero]

lemma half_le (hg : Loopless g) {l : Lane u g r k} {f : CellTag R S → Fin k} (h : attached l f)
    (i : Fin k) :
    halfBits (g:=g) (u.slices g) f i ≤ volume g (cluster l.group i) := by
  let V := cluster l.group i
  let w := u.slices g
  let F (k : Option (CellTag R S × Bool)) :=
    ∑ e : At w.tag k, touch g V e.val
  have he (t : CellTag R S) (s : Bool) (ht : f t=i) : F (some (t,s)) = w.length t s := by
    have hh (e : At w.tag (some (t,s))) : touch g V e.val = 1 := by
      apply cluster_touch
      rw [← ht]
      exact h t s e.val e.property
    simp [F,hh,Slices.length]
  apply le_trans _ (touch_le hg V)
  rw [half_sum]
  have hc : ∑ k, F k = ∑ e, touch g V e := Fintype.sum_fiberwise w.tag (touch g V)
  rw [← hc,Fintype.sum_option]
  conv_rhs => rhs; rw [Fintype.sum_prod_type]
  apply le_trans _ (Nat.le_add_left _ _)
  apply sum_le_sum
  intro t _
  by_cases ht : f t=i
  · simp only [ite_eq_left ht,Fintype.sum_bool,he _ _ ht]
    exact le_rfl
  · rw [ite_eq_right ht]
    exact Nat.zero_le _

lemma equal_univ {I : Type} {a b : Fintype I} : @univ I a = @univ I b := by
  rw [Subsingleton.elim a b]

lemma inside_count (l : Lane u g r k) (i : Fin k) :
    Fintype.card (l.Inside i) = 2^(Fintype.card (At l.key (some i)) +
      halfBits (g:=g) (u.slices g) l.start i + halfBits (g:=g) (u.slices g) l.finish i) := by
  let w := u.slices g
  have ha (j : (u.spread g).d.J) : Fintype.card ((u.spread g).d.Alpha j) =
      2^(w.width j true+w.width j false) := by
    change Fintype.card (Fin (2^w.width j true) × Fin (2^w.width j false)) = _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,pow_add]
  have hb (j : (u.spread g).d.J) : Fintype.card ((u.spread g).d.Beta j) =
      2^(w.width j true+w.width j false) := by
    change Fintype.card (Fin (2^w.width j false) × Fin (2^w.width j true)) = _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,pow_add,mul_comm]
  simp only [Lane.Inside,Lane.Local,Boxes.Half,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_pi,ha,hb,← pow_add,prod_pow_eq_pow_sum,← add_assoc]
  unfold halfBits
  apply congrArg (fun z : ℕ => 2^z)
  refine congrArg₂ Nat.add (congrArg (Nat.add _) ?_) ?_
  · exact sum_congr equal_univ fun _ _ => rfl
  · exact sum_congr equal_univ fun _ _ => rfl

theorem internal_choices (hg : Loopless g) (l : Lane u g r k)
    (h : attached l l.start ∧ attached l l.finish) (i : Fin k) :
    Fintype.card (l.Inside i) ≤ 2^(3*volume g (cluster l.group i)) := by
  rw [inside_count]
  exact Nat.pow_le_pow_right (by decide)
    (by linarith only [private_le hg l i,half_le hg h.1 i,half_le hg h.2 i])

#print axioms inside_count
#print axioms internal_choices
end
end Rectangles.Grid.Binary
