import BinarySlotMap
import BinaryTree

namespace Rectangles.Grid.Binary
open Finset Cube
open scoped Classical
noncomputable section

abbrev Profile (n : ℕ) :=
  {z : Pair n → Fin (n^2+1) // ∃ i, (z i).val = n^2}

def slotsFor {n : ℕ} (h : ℕ) (z : Profile n) (i : Pair n) := h * (z.val i).val

def widths {n : ℕ} (d : Wiring n) (i : Pair n) :=
  ∑ e, if joins (d.src e) (d.dst e) i.val.1 i.val.2 then 1 else 0

def positions (m : ℕ) : Fin (2^m) ≃ Cube.Point m :=
  Fintype.equivOfCardEq (by simp [Cube.Point])

/-- An item is accepted after checking the exact single-copy identity,
    the rank, the directions and the squared lengths. -/
structure Item {m : ℕ} (z : Profile (2^m)) where
  step : ℕ
  positive : 0 < step
  cert : Transfer (lines (slotsFor step z))
  test : cert.checked
  terms : Fintype.card cert.A ≤ 2^step
  label : ∀ a, (cert.supply a).E → Fin m
  edge : ∀ a e j, positions m ((cert.supply a).src e) j ≠
    positions m ((cert.supply a).dst e) j ↔ j = label a e
  small : ∀ a, 2 * norm2 (widths (cert.supply a)) ≤
    (1+1/(m:ℝ)) * ((2^m:ℕ):ℝ) * norm2 (slotsFor step z)

structure Book (m : ℕ) where
  block : Grid.Fast.SquareBlock m
  byProfile : ∀ z : Profile (2^m), Item z

def Book.short {m : ℕ} (b : Book m) (t : ℕ) :=
  b.block.h ≤ t ∧ b.block.rank ≤ t ∧ ∀ z, (b.byProfile z).step ≤ t

section
variable {n : ℕ} {g : BitGraph n}

structure Maximum (g : BitGraph n) where
  val : ℕ
  pos : 0 < val
  bound : ∀ i, lengths g i ≤ val
  top : ∃ i, lengths g i = val

def maximum (g : BitGraph n) (hg : Loopless g) [Nonempty g.E] : Maximum g :=
  let h := maximum_length g hg
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2⟩

namespace Maximum
variable (B : Maximum g)

def profile : Profile n where
  val i := ⟨entry (n^2) B.val (lengths g i),Nat.lt_succ_of_le (entry_bound B.pos (B.bound i))⟩
  property := by
    obtain ⟨i,hi⟩ := B.top
    exact ⟨i,by simp [hi,entry_attained B.pos]⟩

def times (h : ℕ) := copies (n^2) B.val h

lemma room (hn : 0 < n) {h : ℕ} (hp : 0 < h) (i : Pair n) :
    lengths g i ≤ B.times h * slotsFor h B.profile i := by
  have he := (padded_bounds B.pos hp (pow_pos hn 2) (B.bound i)).1
  rw [padded,mul_assoc] at he
  exact he

lemma square : (B.val:ℝ)^2 ≤ g.energy := by
  obtain ⟨i,hi⟩ := B.top
  rw [← norm_lengths,norm2,← hi]
  exact single_le_sum (f:=fun i => (lengths g i:ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
end Maximum
end

section
variable {m : ℕ} {g : BitGraph (2^m)} (hg : Loopless g)
    (B : Maximum g) (f : Item B.profile)

def assignments : Slots g.wires (lines (slotsFor f.step B.profile)) :=
  pack hg _ (B.room (by positivity) f.positive)

def expanded : Transfer g.wires := (assignments hg B f).batch f.cert

abbrev Choice (B : Maximum g) (f : Item B.profile) :=
  Fin (B.times f.step) → f.cert.A

def converted (a : Choice B f) := (expanded hg B f).graph a g.atView

theorem batch_valid : (expanded hg B f).checked :=
  (assignments hg B f).batch_checked _ f.test

def drawing (a : Choice B f) : Drawing (converted hg B f a) m where
  pos := positions m
  axis e := f.label (a e.1) e.2
  diff e i := f.edge (a e.1) e.2 i

lemma converted_lengths (a : Choice B f) (i : Pair (2^m)) :
    lengths (converted hg B f a) i =
      ∑ j, widths (f.cert.supply (a j)) i := by
  rw [lengths,width_sum]
  exact Fintype.sum_sigma (fun e : Σ j, (f.cert.supply (a j)).E =>
    if joins ((f.cert.supply (a e.1)).src e.2) ((f.cert.supply (a e.1)).dst e.2)
      i.val.1 i.val.2 then 1 else (0:ℕ))

theorem converted_bound (a : Choice B f) :
    2 * (Drawing.sumSq (converted hg B f a):ℝ) ≤
      (1+1/(m:ℝ)) * ((2^m:ℕ):ℝ) * ((1+5/((2^m:ℕ):ℝ))*g.energy +
        4*(f.step:ℝ)^2*((2^m:ℕ):ℝ)^7) := by
  rw [sumSq_eq _ (drawing hg B f a).disjoint_ends,← norm_lengths,← norm_lengths g]
  rw [funext (converted_lengths hg B f a)]
  exact supply_norm (by positivity) B.pos f.positive (by positivity) _ B.bound B.top
    (card_pair_le _) (fun j => widths (f.cert.supply (a j))) (fun j => f.small _)

theorem choices_count : Fintype.card (Choice B f) ≤ 2^(B.times f.step * f.step) := by
  rw [Fintype.card_fun,Fintype.card_fin,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left f.terms _
end

#print axioms batch_valid
#print axioms converted_lengths
#print axioms converted_bound
#print axioms choices_count
end
end Rectangles.Grid.Binary
