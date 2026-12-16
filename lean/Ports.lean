import WindowSize
import TwoCuts
import Mathlib.Data.Fintype.EquivFin

namespace Rectangles.Grid
open Finset
noncomputable section

variable {N h k r : ℕ}

def serial (d : ℕ) (hr : r ≤ N) : Fin (ranks d r) ≃ ↥(window N d r) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,window_card d hr])).symm

lemma window_sum (d : ℕ) (hr : r ≤ N) (f : Bag (Fin N) → ℚ) :
    (∑ b ∈ window N d r, f b) = ∑ j : Fin (ranks d r), f (serial d hr j).val := by
  rw [← sum_attach (window N d r) f]
  symm
  exact Fintype.sum_equiv (serial d hr) _ (fun b => f b.val) fun _ => rfl

abbrev span (h k : ℕ) := 2*(h+k)
abbrev Page (h k : ℕ) := Fin (span h k + 1)

def upper (row : Bool) (i : Page h k) :=
  if row then span h k - i.val else i.val

theorem upper_ok (row : Bool) (i : Page h k) : upper row i ≤ span h k := by
  rw [upper]
  split
  · exact Nat.sub_le _ _
  · exact Nat.le_of_lt_succ i.isLt

def port (row : Bool) (i : Page h k) (j : Fin (ranks (2*h) (upper row i))) :
    Bag (Fin (span h k)) := (serial (2*h) (upper_ok row i) j).val

def left (row : Bool) (i : Page h k) (x : h.Partition) (w : k.Partition)
    (j : Fin (ranks (2*h) (upper row i))) :=
  let b := port row i j
  let a := toBag (span h k) w
  if row then first h (toOps x) b a (i.val+mass size b) (2*k)
  else first h (toOps x) a b i.val (mass size b)

def right (row : Bool) (i : Page h k) (w : k.Partition) (v : h.Partition)
    (j : Fin (ranks (2*h) (upper row i))) :=
  let b := port row i j
  let a := toBag (span h k) w
  if row then second h (toOps v) a b else second h (toOps v) b a

def term (i : Page h k) (x : h.Partition) (y u : k.Partition) (v : h.Partition) :=
  piece h (toOps x) (toOps v) (toBag (span h k) u) (toBag (span h k) y) i.val

theorem port_cut (row : Bool) (i : Page h k)
    (x : h.Partition) (y u : k.Partition) (v : h.Partition) :
    term i x y u v =
    ∑ j, left row i x (if row then y else u) j * right row i (if row then u else y) v j := by
  have hn : k ≤ span h k := by unfold span; omega
  have hi : i.val ≤ span h k := Nat.le_of_lt_succ i.isLt
  unfold term
  cases row
  · rw [col_cut _ _ _ _ (ops_height x) (ops_height v) (toBag_mass y hn) le_rfl hi,
      window_sum (2*h) hi]
    rfl
  · rw [row_cut _ _ _ _ (ops_height x) (ops_height v) (toBag_mass u hn) (toBag_mass y hn)
      le_rfl hi,window_sum (2*h) (Nat.sub_le (span h k) i.val)]
    rfl

theorem term_sum (x : h.Partition) (y u : k.Partition) (v : h.Partition) :
    (∑ i : Page h k, term i x y u v) =
    if x=v ∧ y=u then (h.factorial:ℚ) else 0 := by
  have hn : k ≤ span h k := by unfold span; omega
  have hh := piece_total _ _ _ _ (ops_height x) (ops_height v) (toBag_mass u hn) (toBag_mass y hn)
  simp only [ops_perm,(bag_injective hn).eq_iff,eq_comm (a := u) (b := y)] at hh
  rw [← Fin.sum_univ_eq_sum_range] at hh
  exact hh

#print axioms port_cut
#print axioms term_sum
end
end Rectangles.Grid
