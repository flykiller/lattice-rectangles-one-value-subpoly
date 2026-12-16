import BinaryConclusion
import BinaryHardy
import BinaryDecoders

/- One positive input n. The same fixed search is used in the answer
   and the work count. No numerical estimate enters the exactness proof. -/
namespace Rectangles.Grid.Binary
open Filter Real Asymptotics
noncomputable section

def answer := program codes.search

def charges := codes.charged

theorem answer_exact {n : ℕ} (hn : 0 < n) :
    answer n = (Geometry.rectangles n).card :=
  codes.exact_result hn

variable (hp : PartitionEstimate) (ht : CubeCode.Conversion) (hs : SquareCode.RankUpper)
include hp ht hs

/-- The three external mathematical inputs are the partition estimate,
    the fixed-motif conversion and the square rank upper bound. -/
theorem one_value (p : ℕ) (base : ℕ → ℕ) :
    (∀ n, 0 < n → answer n = (Geometry.rectangles n).card) ∧
    HasBound (charges p base) (9*√6/2) ∧ SubpowerTime (charges p base) := by
  obtain ⟨_,_,hr⟩ := hp.rounded
  exact codes.one_value (available hs ht) hr p base

/-- Application to any time count dominated by the compositional model.
    The inequality in this statement is an explicit hypothesis. -/
theorem time_bound (p : ℕ) (base T : ℕ → ℕ)
    (htime : ∀ᶠ n in atTop, T n ≤ charges p base n) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (T n:ℝ) ≤ (2:ℝ)^((9*√6/2+ε)*(lb n / √(lb (lb n))))) ∧
    (∀ ε : ℝ, 0 < ε → (fun n : ℕ => (T n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)^ε)) := by
  obtain ⟨_,_,hr⟩ := hp.rounded
  exact codes.time_of_le (available hs ht) hr p base T htime

theorem below_half (p : ℕ) (base : ℕ → ℕ) :
    (fun n : ℕ => (charges p base n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)^((1:ℝ)/2)) :=
  (one_value hp ht hs p base).2.2 _ (by norm_num)

#print axioms answer_exact
#print axioms one_value
#print axioms time_bound
#print axioms below_half
end
end Rectangles.Grid.Binary
