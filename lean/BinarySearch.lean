import BinaryLibrary

/- Finite search over a supplied decoder. The decoder returns a
   certificate with its checks or indicates a failed code. -/
namespace Rectangles.Grid.Binary
open Filter Finset
open scoped Classical
noncomputable section

def scan {X : Type*} (f : ℕ → Option X) : ℕ → Option X
  | 0 => f 0
  | t+1 => match scan f t with
      | some x => some x
      | none => f (t+1)

lemma scanned {X : Type*} {f : ℕ → Option X} {t : ℕ} {x : X} (h : scan f t = some x) :
    ∃ k ≤ t, f k = some x := by
  induction t with
  | zero => exact ⟨0,le_rfl,h⟩
  | succ t ih =>
    rw [scan] at h
    split at h
    next y hy =>
      cases h
      obtain ⟨k,hk,hf⟩ := ih hy
      exact ⟨k,hk.trans (Nat.le_succ _),hf⟩
    next => exact ⟨_,le_rfl,h⟩

lemma scan_ok {X : Type*} {f : ℕ → Option X} {t k : ℕ}
    (hk : k ≤ t) (h : (f k).isSome = true) : (scan f t).isSome = true := by
  induction t with
  | zero => rw [show k=0 by omega] at h; exact h
  | succ t ih =>
    rw [scan]
    split
    · rfl
    next he =>
      rcases eq_or_lt_of_le hk with rfl|hl
      · exact h
      · have := ih (Nat.le_of_lt_succ hl)
        simp [he] at this

structure Codes where
  square : ∀ m : ℕ, ℕ → Option (Fast.SquareBlock m)
  transfer : ∀ (m : ℕ) (z : Profile (2^m)), ℕ → Option (Item z)
  block_size : ∀ {m k b}, square m k = some b → b.h ≤ k ∧ b.rank ≤ k
  item_size : ∀ {m z k x}, transfer m z k = some x → x.step ≤ k

namespace Codes
variable (c : Codes)

def lookup (t m : ℕ) : Option (Book m) :=
  match scan (c.square m) t with
  | none => none
  | some b =>
    if h : ∀ z, (scan (c.transfer m z) t).isSome = true then
      some ⟨b,fun z => (scan (c.transfer m z) t).get (h z)⟩
    else none

def search : Attempt := fun t m => (c.lookup t m).map Book.library

def Available : Prop := ∀ m, 0 < m →
  (∃ i, (c.square m i).isSome = true) ∧
  ∀ z, ∃ i, (c.transfer m z i).isSome = true

theorem short {t m : ℕ} {b : Book m} (h : c.lookup t m = some b) : b.short t := by
  rw [lookup] at h
  split at h
  · contradiction
  next v hv =>
    split at h
    next hh =>
      obtain ⟨k,hk,hs⟩ := scanned hv
      have hl := c.block_size hs
      cases h
      refine ⟨hl.1.trans hk,hl.2.trans hk,fun z => ?_⟩
      have he := Option.some_get (hh z)
      obtain ⟨j,hj,hj'⟩ := scanned he.symm
      exact (c.item_size hj').trans hj
    · contradiction

theorem complete (h : c.Available) : Complete c.search := by
  intro m hm
  obtain ⟨⟨k,hk⟩,hc⟩ := h m hm
  have he : ∀ᶠ t in atTop, ∀ z, (scan (c.transfer m z) t).isSome = true := by
    apply eventually_all.2
    intro z
    obtain ⟨i,hi⟩ := hc z
    filter_upwards [eventually_ge_atTop i] with t ht
    exact scan_ok ht hi
  filter_upwards [he,eventually_ge_atTop k] with t hh ht
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (scan_ok ht hk)
  simp [search,lookup,hb,hh]

theorem found (h : c.Available) :
    ∀ᶠ n in atTop, ∃ b : Book (axes c.search n),
      c.lookup (clock n) (axes c.search n) = some b ∧ b.short (clock n) ∧
      program c.search n = count b.library (axes c.search n) (depth c.search n) n := by
  filter_upwards [large_branch (c.complete h)] with n hn
  obtain ⟨lib,hl,hp⟩ := hn.2.2.2.2
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hl
  exact ⟨b,hb,c.short hb,hp⟩

#print axioms short
#print axioms complete
#print axioms found
end Codes
end
end Rectangles.Grid.Binary
