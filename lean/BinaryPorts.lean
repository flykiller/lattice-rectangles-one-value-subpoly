import BinaryCoordinates

namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

lemma sum_on {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p] (f : I → ℕ) :
    ∑ i : Subtype p, f i.val = ∑ i, if p i then f i else 0 := by
  rw [← sum_filter, sum_subtype (p:=p) _ (by simp)]

variable {n R S : ℕ} {u : Position n R S} {g : BitGraph n}
  {r : Bool} {k : ℕ}

def proper (t : CellTag R S) : Prop := t.1.1<t.1.2 ∧ t.2.1<t.2.2

lemma good_tag (e : g.E) (t : CellTag R S) (s : Bool)
    (h : (u.slices g).tag e = some (t,s)) : proper t := by
  change u.cut g e = some (t,s) at h
  unfold Position.cut at h
  dsimp only at h
  split at h
  · contradiction
  next h' =>
    rw [Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.1]
    unfold proper
    dsimp only
    rcases lt_or_gt_of_ne (not_or.mp h').1 with hv|hv <;>
      rcases lt_or_gt_of_ne (not_or.mp h').2 with hx|hx <;>
      simp [hv,hx,hv.le,hx.le]

lemma empty_bad (u : Position n R S) (g : BitGraph n) (t : CellTag R S) (h : ¬proper t) :
    (u.slices g).pieces t = 0 := by
  have he (s : Bool) : (u.slices g).length t s = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun e => h (good_tag e.val t s e.property)⟩
  rw [Slices.pieces,he,he,max_self,zero_add,Nat.div_eq_of_lt]
  have hp := (u.slices g).pos
  omega

lemma sum_good (f : CellTag R S → ℕ) (hz : ∀ t, ¬proper t → f t = 0) :
    (∑ t, f t) = ∑ p : Pair R, ∑ q : Pair S, f (p.val,q.val) := by
  rw [Fintype.sum_prod_type,← Fintype.sum_prod_type (fun pq : Pair R × Pair S =>
    f (pq.1.val,pq.2.val))]
  let v : Pair R × Pair S ↪ CellTag R S :=
    ⟨fun pq => (pq.1.val,pq.2.val),fun a b hh =>
      Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))⟩
  rw [← Fintype.sum_prod_type f]
  symm
  calc
    _ = ∑ t ∈ univ.map v, f t := (sum_map ..).symm
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro t _ ht
      apply hz
      intro hp
      exact ht (mem_map.mpr ⟨(⟨t.1,hp.1⟩,⟨t.2,hp.2⟩),mem_univ _,rfl⟩)

def fan (l : Lane u g r k) (p : (u.spread g).d.Pages) (t : CellTag R S) :=
  ∑ j : Fin ((u.slices g).pieces t), l.bits p ⟨t,j⟩

def pub (l : Lane u g r k) (a : Pair k) :=
  ∑ e : l.Pub, if joins (l.group (g.src e.val.val)) (l.group (g.dst e.val.val))
    a.val.1 a.val.2 then 1 else 0

def ports (l : Lane u g r k) (p : (u.spread g).d.Pages) (a : Pair k) :=
  ∑ t : CellTag R S, if joins (l.start t) (l.finish t) a.val.1 a.val.2
    then fan l p t else 0

lemma fan_good (l : Lane u g r k) (p : (u.spread g).d.Pages)
    (t : CellTag R S) (h : ¬proper t) : fan l p t = 0 := by
  apply sum_eq_zero
  intro j _
  have := j.isLt
  have := empty_bad u g t h
  omega

lemma ports_sum (l : Lane u g r k) (p : (u.spread g).d.Pages) (a : Pair k) :
    ports l p a = ∑ x : Pair R, ∑ y : Pair S,
      if joins (l.start (x.val,y.val)) (l.finish (x.val,y.val)) a.val.1 a.val.2
      then fan l p (x.val,y.val) else 0 := by
  apply sum_good
  intro t ht
  simp [fan_good l p t ht]

lemma port_width (l : Lane u g r k) (p : (u.spread g).d.Pages) (a : Pair k) :
    (l.merged p).width a.val.1 a.val.2 = pub l a + ports l p a := by
  rw [width_sum]
  change (∑ e : l.Port p ⊕ l.Pub,
    if joins (l.fromEdge p e) (l.toEdge p e) a.val.1 a.val.2 then 1 else 0) = _
  rw [Fintype.sum_sum_type,add_comm]
  congr 1
  rw [Fintype.sum_sigma]
  let J := (u.slices g).J
  let f (j : J) := if joins (l.start j.1) (l.finish j.1) a.val.1 a.val.2 then l.bits p j else 0
  trans ∑ j, f j
  · apply sum_congr rfl
    intro j _
    change (∑ _ : Fin (l.bits p j),
      if joins (l.start j.1) (l.finish j.1) a.val.1 a.val.2 then 1 else 0) = f j
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    unfold f
    split <;> simp
  · rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro t _
    change (∑ j : Fin ((u.slices g).pieces t),
      if joins (l.start t) (l.finish t) a.val.1 a.val.2 then l.bits p ⟨t,j⟩ else 0) = _
    by_cases h : joins (l.start t) (l.finish t) a.val.1 a.val.2
    · simp only [ite_eq_left h,fan]
    · simp only [ite_eq_right h,sum_const_zero]

variable (u g) (p : (u.spread g).d.Pages)

def first (i : Pair R) (j : Pair S) := fan (alongRows u g) p (i.val,j.val)
def second (j : Pair S) (i : Pair R) := fan (alongCols u g) p (i.val,j.val)

lemma ports_row (i : Pair R) : ports (alongRows u g) p i = ∑ j, first u g p i j := by
  rw [ports_sum]
  change (∑ a : Pair R, ∑ j : Pair S,
    if joins a.val.1 a.val.2 i.val.1 i.val.2 then first u g p a j else 0) = _
  rw [sum_comm]
  simp [joins_pair]

lemma ports_col (j : Pair S) : ports (alongCols u g) p j = ∑ i, second u g p j i := by
  rw [ports_sum]
  change (∑ i : Pair R, ∑ a : Pair S,
    if joins a.val.1 a.val.2 j.val.1 j.val.2 then second u g p a i else 0) = _
  simp [joins_pair]

#print axioms ports_row
#print axioms ports_col
#print axioms port_width
end
end Rectangles.Grid.Binary
