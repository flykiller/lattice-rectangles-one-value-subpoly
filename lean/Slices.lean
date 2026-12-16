import PortPadding
import BitGraph

namespace Rectangles.Grid
open Finset
open scoped Classical
noncomputable section

/-- Proportional splitting, with the same number of slices for both inputs. -/
def sliceWidth (n c : ℕ) (j : Fin c) : ℕ := (j.val+1)*n/c - j.val*n/c

theorem sum_slices (n c : ℕ) (h : c=0 → n=0) :
    ∑ j : Fin c, sliceWidth n c j = n := by
  let f (k : ℕ) := k*n/c
  have hh (i : ℕ) : f i ≤ f (i+1) :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ i))
  have hm (r : ℕ) : ∑ i ∈ range r, (f (i+1)-f i) = f r := by
    induction r with
    | zero => simp [f]
    | succ r ih => rw [sum_range_succ,ih,Nat.add_sub_of_le (hh r)]
  change (∑ j : Fin c, (f (j.val+1)-f j.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1)-f j) c,hm]
  by_cases hc : c=0
  · simp [f,h hc]
  · exact Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hc)

structure Slices (E T : Type) [Fintype E] [DecidableEq T] where
  tag : E → Option (T × Bool)
  cap : ℕ
  pos : 0 < cap

namespace Slices

variable {E T : Type} [Fintype E] [DecidableEq T] (w : Slices E T)

abbrev Group (t : T) (s : Bool) := At w.tag (some (t,s))
abbrev Plain := At w.tag none
def length (t : T) (s : Bool) := Fintype.card (w.Group t s)

def pieces (t : T) :=
  (max (w.length t true) (w.length t false)+w.cap-1)/w.cap

abbrev J := Σ t, Fin (w.pieces t)
def width (j : w.J) (s : Bool) := sliceWidth (w.length j.1 s) (w.pieces j.1) j.2

theorem empty (t : T) (h : w.pieces t = 0) (s : Bool) : w.length t s = 0 := by
  have hp := w.pos
  by_contra hn
  have hh : w.cap ≤ max (w.length t true) (w.length t false) + w.cap - 1 := by
    cases s <;> omega
  have := (Nat.le_div_iff_mul_le hp).mpr
    (show 1*w.cap ≤ max (w.length t true) (w.length t false) + w.cap - 1 by simpa)
  unfold pieces at h
  omega

theorem total_width (t : T) (s : Bool) :
    ∑ j, w.width ⟨t,j⟩ s = w.length t s :=
  sum_slices _ _ (fun h => w.empty t h s)

def word (j : w.J) (s : Bool) := Fin (2^w.width j s)

abbrev Part (t : T) (s : Bool) := ∀ j, Fin (2^w.width ⟨t,j⟩ s)

def unpack (t : T) (s : Bool) : w.Part t s ≃ (w.Group t s → Bool) :=
  Fintype.equivOfCardEq (by
    simp only [Part,Fintype.card_pi,Fintype.card_fin,prod_pow_eq_pow_sum,
      total_width,prod_const,card_univ,Fintype.card_bool,length])

variable [Fintype T]

def lib := paddedBoxes (fun j : w.J => w.width j true) (fun j => w.width j false)

abbrev Stacks := (a : Option (T × Bool)) → At w.tag a → Bool

def storeParts : ((w.Plain → Bool) × w.lib.Side) ≃ w.Stacks where
  toFun x
    | none => x.1
    | some (t,true) => w.unpack t true (fun j => (x.2 ⟨t,j⟩).1)
    | some (t,false) => w.unpack t false (fun j => (x.2 ⟨t,j⟩).2)
  invFun x := (x none,fun j =>
    ((w.unpack j.1 true).symm (x (some (j.1,true))) j.2,
     (w.unpack j.1 false).symm (x (some (j.1,false))) j.2))
  left_inv x := by
    refine Prod.ext rfl (funext fun j => ?_)
    obtain ⟨t,j⟩ := j
    exact Prod.ext
      (congrFun ((w.unpack t true).symm_apply_apply (fun k => (x.2 ⟨t,k⟩).1)) j)
      (congrFun ((w.unpack t false).symm_apply_apply (fun k => (x.2 ⟨t,k⟩).2)) j)
  right_inv x := by
    funext a
    rcases a with _|⟨t,_|_⟩
    · rfl
    · exact (w.unpack t false).apply_symm_apply (x (some (t,false)))
    · exact (w.unpack t true).apply_symm_apply (x (some (t,true)))

def join := w.storeParts.trans (buckets w.tag).symm

theorem straight (p : w.Plain → Bool) (x : w.lib.Side) (e : w.Plain) :
    w.join (p,x) e.val = p e := by
  exact congrFun (congrFun ((buckets w.tag).apply_symm_apply (w.storeParts (p,x))) none) e

theorem first (p q : w.Plain → Bool) (x y : w.lib.Side) (e : E) (t : T)
    (ht : w.tag e = some (t,true))
    (h : ∀ j, (x ⟨t,j⟩).1 = (y ⟨t,j⟩).1) :
    w.join (p,x) e = w.join (q,y) e := by
  apply bucket_read w.tag (w.storeParts (p,x)) (w.storeParts (q,y)) _ _ ht
  exact congrArg (w.unpack t true) (funext h)

theorem second (p q : w.Plain → Bool) (x y : w.lib.Side) (e : E) (t : T)
    (ht : w.tag e = some (t,false))
    (h : ∀ j, (x ⟨t,j⟩).2 = (y ⟨t,j⟩).2) :
    w.join (p,x) e = w.join (q,y) e := by
  apply bucket_read w.tag (w.storeParts (p,x)) (w.storeParts (q,y)) _ _ ht
  exact congrArg (w.unpack t false) (funext h)

#print axioms total_width
#print axioms first
#print axioms second
end Slices
end
end Rectangles.Grid
