import BinaryTransferCode

/- One common denominator over every local map of every term.
   Multiplying all maps by d changes the scale by d^K. -/
namespace Rectangles.Grid.Binary.CubeCode
open Finset
open scoped Classical
noncomputable section

variable {m r : ℕ} {b : Demand m} (v : Data b r ℚ)

abbrev Addresses := Σ a : Fin r, Addr b (v a).1

def clear (g : Addresses v → ℤ) : Data b r ℤ :=
  fun a => ⟨(v a).1,fun i => g ⟨a,i⟩⟩

lemma one_term (d : ℕ) (g : Addresses v → ℤ)
    (hg : ∀ i, (g i:ℚ) = d * (v i.1).2 i.2)
    (x : (lines b).Row) (a : Fin r) (y : (cube (v a).1).E → Bool) :
    (identity (↑(d^(2^m):ℕ)) (clear v g) Int.cast).weights x a y =
      (d:ℚ)^(2^m) * (identity 1 v id).weights x a y := by
  let val (i : Fin (2^m)) : Addr b (v a).1 :=
    ⟨i,x i,(cube (v a).1).observe y i⟩
  change (∏ i : Fin (2^m), (g ⟨a,val i⟩:ℚ)) =
    (d:ℚ)^(2^m) * ∏ i : Fin (2^m), (v a).2 (val i)
  simp only [hg,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem integral (hv : (identity 1 v id).checked) :
    ∃ d : ℕ, 0 < d ∧ ∃ w : Data b r ℤ, (∀ a, (w a).1 = (v a).1) ∧
      (identity d w Int.cast).checked := by
  obtain ⟨d,hd,g,hg⟩ := denominator (fun i : Addresses v => (v i.1).2 i.2)
  refine ⟨d^(2^m),by positivity,clear v g,fun _ => rfl,?_,?_⟩
  · change (↑(d^(2^m):ℕ):ℚ) ≠ 0
    positivity
  intro x
  have hh := hv.2 x
  change (identity 1 v id).expands x = 1 * (lines b).entry x at hh
  rw [one_mul] at hh
  change (identity (↑(d^(2^m):ℕ)) (clear v g) Int.cast).expands x =
    (↑(d^(2^m):ℕ):ℚ) * (lines b).entry x
  rw [← hh]
  conv_rhs => lhs; rw [Nat.cast_pow]
  unfold Transfer.expands
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  exact sum_congr rfl fun y _ => one_term v d g hg x a y

#print axioms one_term
#print axioms integral
end
end Rectangles.Grid.Binary.CubeCode
