import BinaryBlockCode
import BinaryLogs

namespace Rectangles.Grid.Binary.SquareCode
open Finset Real
noncomputable section

/-- External asymptotic rank bound, in the form for tensor powers of
    multiplication of two-by-two matrices over the rationals. -/
def RankUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h r : ℕ, 0 < h ∧
    (r:ℝ) ≤ (2:ℝ)^((9/4+ε)*h) ∧ ∃ v : Data h r ℚ, Basis 1 v

variable {h r m : ℕ}

lemma integral {v : Data h r ℚ} (hv : Basis 1 v) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : Data h r ℤ, Basis (d:ℤ) z := by
  obtain ⟨d,hd,u,hu⟩ := denominator (fun p : Fin r × Cell h => (v p.1).1 p.2)
  obtain ⟨e,he,w,hw⟩ := denominator (fun p : Fin r × Cell h => (v p.1).2.1 p.2)
  obtain ⟨f,hf,y,hy⟩ := denominator (fun p : Fin r × Cell h => (v p.1).2.2 p.2)
  refine ⟨d*e*f,by positivity,fun t => (fun x => u (t,x),fun x => w (t,x),
    fun x => y (t,x)),?_⟩
  intro a b i j s k
  have hh := congrArg (fun q : ℚ => (d:ℚ)*e*f*q) (hv a b i j s k)
  apply Int.cast_injective (α:=ℚ)
  dsimp only at hh ⊢
  rw [Int.cast_sum]
  simp only [Int.cast_mul,hu,hw,hy]
  rw [mul_sum] at hh
  refine Eq.trans ?_ (hh.trans ?_)
  · apply sum_congr rfl
    intro t _
    ring
  · split_ifs <;> push_cast <;> ring

lemma discrete (hm : 0 < m)
    (hu : (r:ℝ) ≤ (2:ℝ)^((9/4+1/(m:ℝ))*h)) :
    r^(4*m) ≤ 2^(h*(9*m+4)) := by
  have h1 := pow_le_pow_left₀ (by positivity) hu (4*m)
  have he : (9/4+1/(m:ℝ))*h*(↑(4*m:ℕ):ℝ) = (↑(h*(9*m+4):ℕ):ℝ) := by
    push_cast
    field_simp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),he,Real.rpow_natCast] at h1
  exact_mod_cast h1

theorem succeeds (hr : RankUpper) (hm : 0 < m) :
    ∃ k, (decode m k).isSome = true := by
  obtain ⟨h,r,hp,hu,v,hv⟩ := hr (1/(m:ℝ)) (by positivity)
  let d := 2^(2*h)-r
  have hs : r+d = max r (2^(2*h)) := by unfold d; omega
  have hl : 2^(2*h) ≤ r+d := by rw [hs]; exact le_max_right _ _
  have hx : (r+d)^(4*m) ≤ 2^(h*(9*m+4)) := by
    rw [hs]
    rcases le_total (2^(2*h)) r with h0|h0
    · rw [max_eq_left h0]
      exact discrete hm hu
    · rw [max_eq_right h0,← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith
  obtain ⟨s,hz,z,hb⟩ := integral (padded hv d)
  let x : Raw := ⟨h,s,r+d,z⟩
  have hg : Good m x := ⟨hp,hz,hl,hx,hb⟩
  exact ⟨_,File.accepts fields (Good m) (block m) x hg⟩

#print axioms integral
#print axioms discrete
#print axioms succeeds
end
end Rectangles.Grid.Binary.SquareCode
