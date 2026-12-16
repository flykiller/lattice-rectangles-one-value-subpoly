import Lane

namespace Rectangles.Grid.Lane
open Finset
open scoped Classical
noncomputable section

variable {n R S : ℕ} {u : Position n R S} {g : BitGraph n}
  {r : Bool} {k : ℕ} (l : Lane u g r k)

abbrev wires (i : Fin n) (p : l.Pub → Bool) (a : l.All) :=
  (u.spread g).wire i (l.route (p,a))

lemma at_start {t : CellTag R S} {a b : l.All} {i : Fin n}
    (j : Fin ((u.slices g).pieces t)) (ha : a (l.group i)=b (l.group i))
    (h : l.group i = l.start t) (p q : l.Pub → Bool) :
    (u.spread g).firstEnd r (l.route (p,a)) ⟨t,j⟩ =
      (u.spread g).firstEnd r (l.route (q,b)) ⟨t,j⟩ := by
  rw [h] at ha
  rw [oneEnd,oneEnd]
  exact congrArg (fun z : l.Inside (l.start t) => z.2.1 ⟨⟨t,j⟩,rfl⟩) ha

lemma at_finish {t : CellTag R S} {a b : l.All} {i : Fin n}
    (j : Fin ((u.slices g).pieces t)) (ha : a (l.group i)=b (l.group i))
    (h : l.group i = l.finish t) (p q : l.Pub → Bool) :
    (u.spread g).secondEnd r (l.route (p,a)) ⟨t,j⟩ =
      (u.spread g).secondEnd r (l.route (q,b)) ⟨t,j⟩ := by
  rw [h] at ha
  rw [otherEnd,otherEnd]
  exact congrArg (fun z : l.Inside (l.finish t) => z.2.2 ⟨⟨t,j⟩,rfl⟩) ha

lemma take_first (e : g.E) (i : Fin n) (hi : i=g.src e ∨ i=g.dst e) (t : CellTag R S)
    (ht : (u.slices g).tag e = some (t,true))
    (p q : l.Pub → Bool) (a b : l.All) (h : a (l.group i)=b (l.group i))
    (j : Fin ((u.slices g).pieces t)) :
    (l.wires i p a ⟨t,j⟩).1 = (l.wires i q b ⟨t,j⟩).1 := by
  have hh := l.hits e i hi t true ht
  change (if decide (u.rows i=t.1.1) then ((l.route (p,a)).2.1 ⟨t,j⟩).1
      else ((l.route (p,a)).2.2 ⟨t,j⟩).1) =
    (if decide (u.rows i=t.1.1) then ((l.route (q,b)).2.1 ⟨t,j⟩).1
      else ((l.route (q,b)).2.2 ⟨t,j⟩).1)
  by_cases hu : u.rows i=t.1.1
  · simp only [hu,decide_true,ite_true]
    have ht' := congrArg Prod.fst (l.at_start j h (by simpa [hu] using hh) p q)
    exact ht'
  · simp only [hu,decide_false,Bool.false_eq_true,ite_false]
    have ht' := congrArg Prod.snd (l.at_finish j h (by simpa [hu] using hh) p q)
    exact ht'

lemma take_second (e : g.E) (i : Fin n) (hi : i=g.src e ∨ i=g.dst e) (t : CellTag R S)
    (ht : (u.slices g).tag e = some (t,false))
    (p q : l.Pub → Bool) (a b : l.All) (h : a (l.group i)=b (l.group i))
    (j : Fin ((u.slices g).pieces t)) :
    (l.wires i p a ⟨t,j⟩).2 = (l.wires i q b ⟨t,j⟩).2 := by
  have hh := l.hits e i hi t false ht
  change (if decide (u.rows i=t.1.1) then ((l.route (p,a)).2.1 ⟨t,j⟩).2
      else ((l.route (p,a)).2.2 ⟨t,j⟩).2) =
    (if decide (u.rows i=t.1.1) then ((l.route (q,b)).2.1 ⟨t,j⟩).2
      else ((l.route (q,b)).2.2 ⟨t,j⟩).2)
  cases r
  · by_cases hu : u.rows i=t.1.1
    · simp [hu]
      exact congrArg Prod.fst (l.at_finish j h (by simpa [hu] using hh) p q)
    · simp [hu]
      have ht' := congrArg Prod.snd (l.at_start j h (by simpa [hu] using hh) p q)
      exact ht'
  · by_cases hu : u.rows i=t.1.1
    · simp [hu]
      have ht' := congrArg Prod.snd (l.at_start j h (by simpa [hu] using hh) p q)
      exact ht'
    · simp [hu]
      exact congrArg Prod.fst (l.at_finish j h (by simpa [hu] using hh) p q)

theorem read_ext (i : Fin n) (p q : l.Pub → Bool) (a b : l.All)
    (h : a (l.group i)=b (l.group i)) (hp : l.matchesAt (l.group i) p q) :
    (u.spread g).old i (l.route (p,a)) = (u.spread g).old i (l.route (q,b)) := by
  apply g.read_ext
  intro e hi
  cases ht : (u.slices g).tag e with
  | none =>
    let f : (u.slices g).Plain := ⟨e,ht⟩
    exact ((u.slices g).straight (l.route (p,a)).1 (l.wires i p a) f).trans
      ((l.plain_at i p q a b h hp f hi).trans
      ((u.slices g).straight (l.route (q,b)).1 (l.wires i q b) f).symm)
  | some z =>
    rcases z with ⟨t,_|_⟩
    · exact (u.slices g).second _ _ (l.wires i p a) (l.wires i q b) e t ht
        (l.take_second e i hi t ht p q a b h)
    · exact (u.slices g).first _ _ (l.wires i p a) (l.wires i q b) e t ht
        (l.take_first e i hi t ht p q a b h)

#print axioms read_ext
end
end Rectangles.Grid.Lane
