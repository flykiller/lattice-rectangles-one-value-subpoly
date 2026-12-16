import Sew

namespace Rectangles.Grid
open Finset
noncomputable section

variable {I P R : Type} [Fintype I] [DecidableEq I] [CommRing R]
  (w : ℕ) (e : I → ℕ) (z : R) (a : ℚ →+* R)
  (C B : P → I → ℚ)

def ground (t s : Bag I) : R := a (vacuum t s) * z^(mass e t)

lemma tilted (c b : I → ℚ) (f : Table I ℚ) :
    (fun t s => a (act c b f t s) * z^(mass e t)) =
      op (fun n => a (c n)*z^(e n)) (fun n => a (b n))
        (fun t s => a (f t s) * z^(mass e t)) := by
  funext t s
  simp only [op_apply,act,hit,map_add,map_sum,map_mul,map_natCast,add_mul,sum_mul]
  congr 1 <;> apply sum_congr rfl <;> intro i _
  · by_cases hi : 0 < t i
    · rw [mass_down e t i hi,pow_add]; ring
    · simp [show t i = 0 by omega]
  · ring

theorem chain_vacuum (v : List P) :
    chain (rightOp e z a C B) (ground e z a) v =
    fun t s => a (matrix C B v t s) * z^(mass e t) := by
  induction v with
  | nil => rfl
  | cons i v ih => rw [chain,ih,matrix,op_apply,tilted]; rfl

def glued := mix (leftOp e z a C B) (rightOp e z a C B) (interaction e z a C B)
    (ground e z a)

theorem normal (x y : List P) (t s : Bag I) (h : ∀ j, s j+y.length ≤ w) :
    sew w e z a C B x y t s = glued e z a C B x y t s := by
  induction x generalizing y t s with
  | nil =>
    rw [sew,matrix,link_vacuum _ _ _ _ _ _ (matrix_bounded w C B y s h),
      glued,mix,chain_vacuum]
  | cons i x ih =>
    rw [sew_cons _ _ _ _ _ _ _ _ _ _ _ h,glued,mix,Pi.add_apply,Pi.add_apply,pluck_apply,pluck_apply]
    congr 1
    · simp only [leftOp,op_apply,act,hit]
      congr 1 <;> apply sum_congr rfl <;> intro j _
      · rw [ih y _ s h]; rfl
      · have hh (n : I) : down s j n + y.length ≤ w := by
          exact le_trans (Nat.add_le_add_right (Nat.sub_le _ _) _) (h n)
        rw [ih y _ _ hh]; rfl
    · apply pluck_congr
      intro j v _ hp
      have hh (n : I) : s n + v.length ≤ w := by
        have hn := h n
        have he := hp.length_eq
        simp only [List.length_cons] at he
        omega
      rw [ih v _ _ hh]
      rfl

theorem normalized (p : P → ℕ) (x y : List P) (t s : Bag I)
    (h : ∀ j, s j+y.length ≤ w) :
    ((1-z)^(height p x+height p y))*sew w e z a C B x y t s =
    mix (fun i => (1-z)^p i • leftOp e z a C B i)
        (fun i => (1-z)^p i • rightOp e z a C B i)
        (fun i j => (1-z)^p i*(1-z)^p j*interaction e z a C B i j)
        (ground e z a) x y t s := by
  rw [mix_scale,factor_height,factor_height,← pow_add,normal _ _ _ _ _ _ _ _ _ _ h]
  rfl

#print axioms normal
#print axioms normalized
end
end Rectangles.Grid
