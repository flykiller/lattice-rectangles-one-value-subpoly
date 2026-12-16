import KernelJet

/- Finite matching polynomial. Coefficients through N agree with the
   transition product. Its exact value at 1 uses only perfect matches
   between the two operator lists. -/
namespace Rectangles.Grid
open Finset Polynomial
noncomputable section

abbrev PolyTable (N : ℕ) := Table (Fin N) ℚ[X]
def start (N : ℕ) : PolyTable N := ground size X C

def front (N : ℕ) (i : ℕ) : PolyTable N →ₗ[ℚ[X]] PolyTable N :=
  (1-X:ℚ[X])^(energy i) • leftOp size X C birth death i
def back (N : ℕ) (i : ℕ) : PolyTable N →ₗ[ℚ[X]] PolyTable N :=
  (1-X:ℚ[X])^(energy i) • rightOp size X C birth death i

def four (N : ℕ) := mix (front N) (back N) kernel (start N)

variable {N : ℕ}

theorem face_comm (i j : ℕ) (v : PolyTable N) :
    front N i (back N j v) = back N j (front N i v) := by
  simp only [front,back,LinearMap.smul_apply,map_smul]
  rw [smul_comm]
  exact congrArg _ (congrArg _ (act_comm _ _ _ _ v))

theorem face_congr (i : ℕ) (f g : PolyTable N)
    (h : ∀ t s, Jet N (f t s) (g t s)) (t s : Bag (Fin N)) :
    Jet N (front N i f t s) (front N i g t s) := by
  simp only [front,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,leftOp,op_apply,act,hit]
  apply Jet.left
  apply Jet.add <;> apply Jet.sum <;> intro j _ <;> apply Jet.left <;> apply Jet.left <;> apply h

theorem mix_congr (K : ℕ → ℕ → ℚ[X]) (h : ∀ i j, Jet N (K i j) (kernel i j))
    (x y : List ℕ) (t s : Bag (Fin N)) :
    Jet N (mix (front N) (back N) K (start N) x y t s) (four N x y t s) := by
  unfold four
  induction x generalizing y t s with
  | nil => exact Jet.refl _ _
  | cons i x ih =>
    rw [mix,mix]
    simp only [Pi.add_apply,pluck_apply,Pi.smul_apply,smul_eq_mul]
    exact (face_congr i _ _ (ih y) t s).add
      (Jet.pick y fun j l => (h i j).mul (ih l t s))

theorem four_jet (w : ℕ) (x y : List ℕ) (t s : Bag (Fin N))
    (h : ∀ i, s i+y.length ≤ w) :
    Jet N (((1-X)^(height energy x+height energy y))*
      sew w size X C birth death x y t s) (four N x y t s) := by
  rw [normalized _ _ _ _ _ _ _ _ _ _ _ h]
  exact mix_congr _ (kernel_jet N) x y t s

def mates : List ℕ → List ℕ → ℚ
  | [],[] => 1
  | [],_::_ => 0
  | i::x,y => pluck y (fun j l => loss i j * mates x l)

lemma eval_pluck (z : ℚ) (u : List ℕ) (f : ℕ → List ℕ → ℚ[X]) :
    eval z (pluck u f) = pluck u (fun i t => eval z (f i t)) :=
  pluck_map (evalRingHom z).toAddMonoidHom u f

lemma front_vanish (i : ℕ) (u : PolyTable N) (t s : Bag (Fin N)) :
    eval 1 (front N i u t s) = 0 := by
  rw [front,LinearMap.smul_apply]
  simp only [Pi.smul_apply,smul_eq_mul,eval_mul,eval_pow,eval_sub,eval_one,eval_X,
    sub_self,zero_pow (pos_energy i).ne',zero_mul]

theorem four_one (x y : List ℕ) (t s : Bag (Fin N)) :
    eval 1 (four N x y t s) = mates x y * vacuum t s := by
  unfold four
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [mix,chain,start,ground,mates]
    | cons j v =>
      rw [mix,chain,mates,back,LinearMap.smul_apply]
      simp only [Pi.smul_apply,smul_eq_mul,eval_mul,eval_pow,eval_sub,eval_one,eval_X,
        sub_self,zero_pow (pos_energy j).ne',zero_mul]
  | cons i x ih =>
    rw [mix,mates]
    simp only [Pi.add_apply,pluck_apply,Pi.smul_apply,smul_eq_mul,eval_add,
      front_vanish,zero_add]
    rw [eval_pluck,mul_comm,pluck_mul]
    apply pluck_congr
    intro j v _ _
    simp only [kernel,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,ih]
    ring

#print axioms four_jet
#print axioms four_one
end
end Rectangles.Grid
