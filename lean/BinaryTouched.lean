import BinaryOuter

namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

variable {N R S k : ℕ} {u : Position N R S} {g : BitGraph N} {r : Bool}

def touch (g : BitGraph N) (V : Finset (Fin N)) (e : g.E) :=
  if g.src e ∈ V ∨ g.dst e ∈ V then (1:ℕ) else 0

lemma touch_le (hg : Loopless g) (V : Finset (Fin N)) :
    ∑ e, touch g V e ≤ volume g V := by
  rw [volume_sum g hg]
  simp only [pins,Fintype.card_subtype,card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  unfold touch
  split
  next h =>
    obtain ⟨i,hi,he⟩ : ∃ i ∈ V, g.wires.here i e := by
      rcases h with h|h
      · exact ⟨_,h,Or.inl rfl⟩
      · exact ⟨_,h,Or.inr rfl⟩
    exact (ite_eq_left he : (if g.wires.here i e then (1:ℕ) else 0)=1).symm.le.trans
      (single_le_sum (f:=fun i => if g.wires.here i e then 1 else 0)
        (fun _ _ => Nat.zero_le _) hi)
  · exact Nat.zero_le _

lemma cluster_touch (f : Fin N → Fin k) (i : Fin k) (e : g.E)
    (h : f (g.src e) = i ∨ f (g.dst e) = i) : touch g (cluster f i) e = 1 := by
  simp [touch,cluster,h]

def attached (l : Lane u g r k) (f : CellTag R S → Fin k) : Prop :=
  ∀ (t : CellTag R S) s (e : g.E), (u.slices g).tag e = some (t,s) →
    l.group (g.src e) = f t ∨ l.group (g.dst e) = f t

lemma cut_connects (t : CellTag R S) (s : Bool) (e : g.E)
    (he : (u.slices g).tag e = some (t,s)) :
    joins (u.rows (g.src e)) (u.rows (g.dst e)) t.1.1 t.1.2 ∧
    joins (u.cols (g.src e)) (u.cols (g.dst e)) t.2.1 t.2.2 := by
  have hp := good_tag e _ _ he
  have hh := (tag_iff u g e ⟨t.1,hp.1⟩ ⟨t.2,hp.2⟩ s).mp he
  simp only [joins,Position.rows,Position.cols]
  cases s <;> rcases hh with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb]

lemma row_attached (u : Position N R S) (g : BitGraph N) :
    attached (alongRows u g) (alongRows u g).start ∧
    attached (alongRows u g) (alongRows u g).finish := by
  constructor <;> intro t s e he <;>
    have h := (cut_connects t s e he).1 <;> simp only [alongRows] <;> unfold joins at h <;> tauto

lemma col_attached (u : Position N R S) (g : BitGraph N) :
    attached (alongCols u g) (alongCols u g).start ∧
    attached (alongCols u g) (alongCols u g).finish := by
  constructor <;> intro t s e he <;>
    have h := (cut_connects t s e he).2 <;> simp only [alongCols] <;> unfold joins at h <;> tauto

lemma private_le (hg : Loopless g) (l : Lane u g r k) (i : Fin k) :
    Fintype.card (At l.key (some i)) ≤ volume g (cluster l.group i) := by
  let V := cluster l.group i
  have he (e : At l.key (some i)) : touch g V e.val.val = 1 := by
    have hh := e.property
    rw [Lane.key] at hh
    split at hh
    · exact cluster_touch _ _ _ (Or.inl (Option.some.inj hh))
    · contradiction
  let f : At l.key (some i) ↪ g.E :=
    ⟨fun e => e.val.val,fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  apply le_trans _ (touch_le hg V)
  apply le_trans _ (sum_le_sum_of_subset (subset_univ (univ.map f)))
  rw [sum_map]
  change _ ≤ ∑ e : At l.key (some i), touch g V e.val.val
  simp [he]

#print axioms private_le
#print axioms row_attached
#print axioms col_attached
end
end Rectangles.Grid.Binary
