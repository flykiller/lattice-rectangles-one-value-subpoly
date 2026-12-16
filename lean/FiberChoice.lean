import FiberBessel

/- For each candidate, many choices of function and assignment are
   tested simultaneously. The same function can be reused by several
   candidates, provided their conditioning coordinates are disjoint. -/
namespace Rectangles.Grid.Fibers
open Finset Cube
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
variable {J C K : Type} [Fintype J] [DecidableEq J] [Fintype C] [Nonempty C]

omit [Nonempty C] in
theorem total_tests (f : J → (I → A) → ℝ) (idx : C → J)
    (scope : C → Finset I) (v : C → I → A) {r : ℕ}
    (hr : ∀ c, (scope c).card = r)
    (hd : ∀ c d, c ≠ d → idx c = idx d → Disjoint (scope c) (scope d)) :
    (∑ c, (given (f (idx c)) (scope c) (v c) - mean (f (idx c)))^2) * mass A r ≤
      ∑ j, mean (fun x => f j x ^ 2) := by
  rw [← sum_fiberwise univ idx,sum_mul]
  refine sum_le_sum fun j _ => ?_
  let s := univ.filter (fun c => idx c = j)
  have he (c) (hc : c ∈ s) : idx c = j := (mem_filter.mp hc).2
  have hh := disjoint_tests (f j) s scope v (fun c _ => hr c)
    (fun c hc d hd' h => hd c d h ((he c hc).trans (he d hd').symm))
  refine le_trans (le_of_eq ?_) hh
  congr 1
  refine sum_congr rfl fun c hc => ?_
  rw [he c hc]

theorem choice (f : J → (I → A) → ℝ) (idx : C → K → J) (scope : C → K → Finset I)
    {r : ℕ} (hr : ∀ c k, (scope c k).card = r)
    (hd : ∀ c d k l, c ≠ d → idx c k = idx d l → Disjoint (scope c k) (scope d l)) :
    ∃ c, ∀ k v, (Fintype.card C:ℝ) * (given (f (idx c k)) (scope c k) v - mean (f (idx c k)))^2 *
      mass A r ≤ ∑ j, mean (fun x => f j x ^ 2) := by
  by_contra! h
  choose k v hv using h
  have ht := total_tests f (fun c => idx c (k c)) (fun c => scope c (k c)) v
    (fun c => hr c _) (fun c d => hd c d _ _)
  have hp := card_pos C
  have hz := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun c _ => hv c)
  rw [sum_const,card_univ,nsmul_eq_mul,← sum_mul,← mul_sum,mul_assoc] at hz
  exact hz.not_ge (mul_le_mul_of_nonneg_left ht hp.le)

#print axioms total_tests
#print axioms choice
end
end Rectangles.Grid.Fibers
