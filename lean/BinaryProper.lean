import BinaryBudget

namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

def Loopless {n : ℕ} (g : BitGraph n) : Prop := ∀ e, g.src e ≠ g.dst e

lemma all_rows {n R S : ℕ} {u : Position n R S} {g : BitGraph n}
    {r : Bool} {k : ℕ} (l : Lane u g r k) (p : (u.spread g).d.Pages)
    (hl : ∀ t, proper t → l.start t ≠ l.finish t) :
    Loopless (l.merged p) := by
  intro e
  change l.fromEdge p e ≠ l.toEdge p e
  cases e with
  | inl a =>
    apply hl
    by_contra ht
    have hh := empty_bad u g a.1.1 ht
    have hi := a.1.2.isLt
    omega
  | inr e =>
    intro h
    have hh : l.group (g.src e.val.val) = l.group (g.dst e.val.val) := h
    have hk : l.key e.val = none := e.property
    simp [Lane.key,hh] at hk

theorem Visit.loopless {K d : ℕ} {x : BitGraph (K^d)} {k j : ℕ} {g : BitGraph (K^j)}
    (hv : Visit K d x k j g) (hx : Loopless x) : Loopless g := by
  cases hv with
  | start => exact hx
  | row => exact all_rows _ _ (fun t h => h.1.ne)
  | col => exact all_rows _ _ (fun t h => h.2.ne)

theorem Terminal.loopless {s : Attempt} {n : ℕ} {g : BitGraph (side s n)}
    (h : Terminal s n g) : Loopless g := by
  obtain ⟨x,z,k,hh⟩ := h
  have he := hh.loopless (fun e => e.1.property)
  have hc {a b : ℕ} (hv : a=b) (f : BitGraph a) : Loopless (hv ▸ f : BitGraph b) → Loopless f :=
    by subst b; exact id
  exact hc _ g he

def lengths {n : ℕ} (g : BitGraph n) (e : Pair n) := g.width e.val.1 e.val.2

lemma norm_lengths {n : ℕ} (g : BitGraph n) : norm2 (lengths g) = g.energy := by
  simp only [norm2,energy_pairs,Nat.cast_sum,Nat.cast_pow,lengths]

lemma card_pair_le (n : ℕ) : Fintype.card (Pair n) ≤ n^2 := by
  have := count_pairs n
  omega

lemma maximum_length {n : ℕ} (g : BitGraph n) [Nonempty g.E] (hg : Loopless g) :
    ∃ B, 0 < B ∧ (∀ e, lengths g e ≤ B) ∧ ∃ e, lengths g e = B := by
  obtain ⟨a⟩ := ‹Nonempty g.E›
  obtain ⟨i,hi⟩ : ∃ i : Pair n, joins (g.src a) (g.dst a) i.val.1 i.val.2 := by
    rcases lt_or_gt_of_ne (hg a) with h|h
    · exact ⟨⟨(_, _),h⟩,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨⟨(_, _),h⟩,Or.inr ⟨rfl,rfl⟩⟩
  have hp : 0 < lengths g i :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨e,_,h⟩ := exists_max_image univ (lengths g) ⟨i,mem_univ _⟩
  exact ⟨lengths g e,hp.trans_le (h _ (mem_univ _)),fun j => h j (mem_univ _),e,rfl⟩

#print axioms Terminal.loopless
#print axioms maximum_length
#print axioms norm_lengths
end
end Rectangles.Grid.Binary
