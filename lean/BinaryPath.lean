import BinaryStep

namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

abbrev Sheets (K j : ℕ) (g : BitGraph (K^j)) :=
  ((layout g (factor K j)).spread g).d.Pages
abbrev rowChild (K j : ℕ) (g : BitGraph (K^j)) (p : Sheets K j g) :=
  (alongRows (layout g (factor K j)) g).merged p
abbrev colChild (K j : ℕ) (g : BitGraph (K^j)) (p : Sheets K j g) :=
  (alongCols (layout g (factor K j)) g).merged p

def prefersRow (K j : ℕ) (g : BitGraph (K^j)) (p : Sheets K j g) :=
  takeRows (j/2) (j-j/2) (rowChild K j g p) (colChild K j g p)

/-- A node on any expansion of the recursive evaluator. The first
    index counts steps already taken, the second is the current height. -/
inductive Visit (K d : ℕ) (x : BitGraph (K^d)) : (k j : ℕ) → BitGraph (K^j) → Prop
  | start : Visit K d x 0 d x
  | row {k j} {g : BitGraph (K^j)} (prev : Visit K d x k j g) (hj : 1 < j)
      (p : Sheets K j g) (hc : prefersRow K j g p) :
      Visit K d x (k+1) (j/2) (rowChild K j g p)
  | col {k j} {g : BitGraph (K^j)} (prev : Visit K d x k j g) (hj : 1 < j)
      (p : Sheets K j g) (hc : ¬prefersRow K j g p) :
      Visit K d x (k+1) (j-j/2) (colChild K j g p)

variable {K d k j : ℕ} {x : BitGraph (K^d)} {g : BitGraph (K^j)}

lemma half_height {i j : ℕ} (hj : 1 < j) (hi : i ≤ j-j/2) :
    Nat.clog 2 i + 1 ≤ Nat.clog 2 j := by
  have he := Nat.le_pow_clog (by decide : 1 < 2) j
  cases h : Nat.clog 2 j with
  | zero => rw [h,pow_zero] at he; omega
  | succ a =>
    rw [h,pow_succ] at he
    exact Nat.succ_le_succ (Nat.clog_le_of_le_pow (by omega))

theorem Visit.height (hv : Visit K d x k j g) (hd : 0 < d) :
    0 < j ∧ j ≤ d ∧ k + Nat.clog 2 j ≤ Nat.clog 2 d := by
  induction hv with
  | start => exact ⟨hd,le_rfl,by simp⟩
  | @row a b _ _ h _ _ ih =>
    have := half_height (i:=b/2) h (by omega)
    omega
  | @col a b _ _ h _ _ ih =>
    have := half_height h le_rfl
    omega

lemma density_step {u v : ℝ} (hu : 1 ≤ u) (hv : 0 ≤ v)
    {z y a : ℝ}
    (hy : y ≤ u^k*(a+k*v)) (hz : z ≤ u*y+v) :
    z ≤ u^(k+1)*(a+(↑(k+1 : ℕ):ℝ)*v) := by
  have hp := one_le_pow₀ hu (n:=k+1)
  have he := le_mul_of_one_le_left hv hp
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  rw [pow_succ] at he
  linarith only [mul_le_mul_of_nonneg_left hy (le_trans zero_le_one hu),he,hz]

theorem Visit.density_bound {t H : ℝ} (hv : Visit K d x k j g)
    (hd : 0 < d) (hK : 0 < K) (hH : 0 ≤ H) (h : CrossBound H) (ht : 1 ≤ t) :
    density j g ≤ (1+11/t)^k*(density d x + k*(H*((K^d:ℕ):ℝ)^4*t^4)) := by
  have hp : 0 < t := by linarith
  have hu : 1 ≤ 1+11/t := le_add_of_nonneg_right (by positivity)
  have hv' : 0 ≤ H*((K^d:ℕ):ℝ)^4*t^4 := by positivity
  induction hv with
  | start => simp
  | @row l i y prev hj p hc ih =>
    have hh := one_step y (factor K i) p hH h ht (a:=i/2) (b:=i-i/2) (by omega) (by omega)
    dsimp only at hh
    unfold prefersRow rowChild colChild at hc
    rw [ite_eq_left hc,show i/2+(i-i/2)=i by omega] at hh
    refine density_step hu hv' ih (hh.trans ?_)
    have hd' := (prev.height hd).2.1
    have hh' : K^i ≤ K^d := Nat.pow_le_pow_right hK hd'
    gcongr
  | @col l i y prev hj p hc ih =>
    have hh := one_step y (factor K i) p hH h ht (a:=i/2) (b:=i-i/2) (by omega) (by omega)
    dsimp only at hh
    unfold prefersRow rowChild colChild at hc
    rw [ite_eq_right hc,show i/2+(i-i/2)=i by omega] at hh
    refine density_step hu hv' ih (hh.trans ?_)
    have hd' := (prev.height hd).2.1
    have hh' : K^i ≤ K^d := Nat.pow_le_pow_right hK hd'
    gcongr

#print axioms Visit.height
#print axioms Visit.density_bound
end
end Rectangles.Grid.Binary
