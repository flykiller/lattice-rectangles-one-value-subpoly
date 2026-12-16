import BinaryQueries

namespace Rectangles.Grid.Binary
open Filter Finset Cube Cube.Drawing
open scoped Classical Topology
noncomputable section

/-- The actual list of contractions returned by the library, including
    a single scalar contraction for an edgeless terminal graph. -/
structure Calls (m : ℕ) where
  I : Type
  [fi : Fintype I]
  graph : I → BitGraph (2^m)
  divisor : ℚ

attribute [instance] Calls.fi

namespace Book
variable {m : ℕ} (b : Book m) (g : BitGraph (2^m)) (hg : Loopless g)

def calls : Calls m :=
  if h : Nonempty g.E then
    let B := @maximum _ g hg h
    let f := b.byProfile B.profile
    ⟨Choice B f,converted hg B f,(expanded hg B f).scale⟩
  else ⟨Unit,fun _ => g,1⟩

theorem calls_exact :
    b.library.apply (2^m) g =
      (∑ i : (b.calls g hg).I, (b.library.order (2^m) ((b.calls g hg).graph i)).solve) /
        (b.calls g hg).divisor := by
  by_cases h : Nonempty g.E
  · rw [calls,dite_eq_left h,b.convert g hg]
    dsimp only
    simp_rw [at_cube]
  · have : IsEmpty g.E := not_nonempty_iff.mp h
    rw [calls,dite_eq_right h,b.scalar]
    simp [b.at_cube]

end Book

variable {s : Attempt} {H : ℝ}

def Covered (s : Attempt) (H : ℝ) (n : ℕ) :=
  ∀ b : Book (axes s n), b.short (clock n) →
    ∀ (g : BitGraph (side s n)) (hg : Terminal s n g),
    let f := b.calls g hg.loopless
    Fintype.card f.I ≤ 2^copyBits s n ∧
      ∀ a : f.I, GoodCube s H n (f.graph a) ∧
        Planned b (f.graph a) (treeBits s H n)

theorem covered (ha : Complete s) (hH : 0 ≤ H) (h : CrossBound H) :
    ∀ᶠ n in atTop, Covered s H n := by
  filter_upwards [scheduled ha hH h,coarse_terminal ha hH h] with n hh hc
  intro b hb g hg
  dsimp only
  unfold Book.calls
  by_cases hj : Nonempty g.E
  · rw [dite_eq_left hj]
    let B := maximum g hg.loopless
    let f := b.byProfile B.profile
    have ht : f.step ≤ clock n := hb.2.2 _
    constructor
    · exact (choices_count B f).trans (Nat.pow_le_pow_right (by decide)
        (copies_fit B f (hc g hg) ht))
    · intro a
      exact hh b hb g hg _ _ ht (converted_bound hg.loopless B f a)
        (drawing hg.loopless B f a) rfl
  · have : IsEmpty g.E := not_nonempty_iff.mp hj
    rw [dite_eq_right hj]
    constructor
    · exact Nat.two_pow_pos _
    · intro _
      exact hh b hb g hg _ _ (Nat.zero_le _) (empty_supply s n g) (emptyDrawing g) rfl

theorem all_leaves (ha : Complete s) {A C : ℝ} (hr : PartitionLaw A C) :
    ∃ H, 0 ≤ H ∧ CrossBound H ∧
      (∀ᶠ n in atTop, Covered s H n) ∧
      Tendsto (fun n => ((treeBits s H n + copyBits s n:ℕ):ℝ) / scaleU n) atTop
        (𝓝 (9*Real.sqrt 6/2)) := by
  obtain ⟨H,hH,h⟩ := crossing_estimate hr
  refine ⟨H,hH,h,covered ha hH h,?_⟩
  simp only [Nat.cast_add,add_div]
  simpa only [add_zero] using (leading_limit ha H).add (copy_limit ha)

#print axioms Book.calls_exact
#print axioms covered
#print axioms all_leaves
end
end Rectangles.Grid.Binary
