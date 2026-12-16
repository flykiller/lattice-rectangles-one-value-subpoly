import BinaryTotal
import BinaryAsymptotic

/- The search in the evaluator and the cost recurrence use the same book.
   The finite fallback can have any (finite) cost. -/
namespace Rectangles.Grid.Binary.Codes
open Filter Real
noncomputable section

variable (c : Codes)

def charged (p : ℕ) (fallback : ℕ → ℕ) (n : ℕ) : ℕ :=
  if axes c.search n = 0 ∨ depth c.search n = 0 then fallback n
  else match c.lookup (clock n) (axes c.search n) with
    | none => fallback n
    | some b => work p c.search n b

theorem exact_result {n : ℕ} (hn : 0 < n) :
    program c.search n = (Geometry.rectangles n).card :=
  program_exact c.search hn

variable {A C : ℝ} (hc : c.Available) (hr : PartitionLaw A C)
include hc hr

theorem assembled (p : ℕ) (fallback : ℕ → ℕ) :
    ∃ H, 0 ≤ H ∧ CrossBound H ∧ Rate (totalBits p c.search H) (9*√6/2) ∧
      ∀ᶠ n in atTop, Covered c.search H n ∧
        charged c p fallback n ≤ 2^totalBits p c.search H n ∧
        ∃ b : Book (axes c.search n),
          c.lookup (clock n) (axes c.search n) = some b ∧ b.short (clock n) ∧
          charged c p fallback n = work p c.search n b ∧
          program c.search n = count b.library (axes c.search n) (depth c.search n) n := by
  obtain ⟨H,hH,h⟩ := crossing_estimate hr
  have ha := c.complete hc
  refine ⟨H,hH,h,leading_cost ha H p,?_⟩
  filter_upwards [large_branch ha,c.found hc,work_bound ha hH h hr p,
    covered ha hH h] with n hl hf hw hv
  obtain ⟨b,hb,hs,hp⟩ := hf
  have hno : ¬ (axes c.search n = 0 ∨ depth c.search n = 0) :=
    not_or.mpr ⟨hl.1.ne',hl.2.1.ne'⟩
  have he : charged c p fallback n = work p c.search n b := by
    rw [charged,ite_eq_right hno,hb]
  exact ⟨hv,he.trans_le (hw b hs),b,hb,hs,he,hp⟩

theorem time_of_le (p : ℕ) (fallback T : ℕ → ℕ)
    (hT : ∀ᶠ n in atTop, T n ≤ charged c p fallback n) :
    HasBound T (9*√6/2) ∧ SubpowerTime T := by
  obtain ⟨H,_,_,hl,h⟩ := c.assembled hc hr p fallback
  have he : ∀ᶠ n in atTop, T n ≤ 2^totalBits p c.search H n := by
    filter_upwards [hT,h] with n hn hm
    exact hn.trans hm.2.1
  exact ⟨hl.upper he,hl.subpower he⟩

theorem one_value (p : ℕ) (fallback : ℕ → ℕ) :
    (∀ n, 0 < n → program c.search n = (Geometry.rectangles n).card) ∧
    HasBound (charged c p fallback) (9*√6/2) ∧
    SubpowerTime (charged c p fallback) :=
  ⟨fun _ h => c.exact_result h,
   c.time_of_le hc hr p fallback _ (Eventually.of_forall fun _ => le_rfl)⟩

#print axioms exact_result
#print axioms assembled
#print axioms time_of_le
#print axioms one_value
end
end Rectangles.Grid.Binary.Codes
