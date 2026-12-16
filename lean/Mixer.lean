import Pluck

/- Wick expansion for two finite lists of operators. Only the two
   unpaired operators at opposite sides must commute. -/
namespace Rectangles.Grid
noncomputable section

variable {R A P : Type} [CommRing R] [AddCommGroup A] [Module R A]
  (L M : P → A →ₗ[R] A) (K : P → P → R) (v : A)

def chain : List P → A
  | [] => v
  | i::x => L i (chain x)

def mix : List P → List P → A
  | [],y => chain M v y
  | i::x,y => L i (mix x y) + pluck y (fun j t => K i j • mix x t)

lemma linear_pluck (f : A →ₗ[R] A) (x : List P) (G : P → List P → A) :
    f (pluck x G) = pluck x (fun i r => f (G i r)) :=
  pluck_map f.toAddMonoidHom x G

theorem mix_empty (x : List P) : mix L M K v x [] = chain L v x := by
  induction x with
  | nil => rfl
  | cons i x ih => rw [mix,pluck,add_zero,chain,ih]

lemma pluck_interchange (x y : List P) (f : P → List P → P → List P → A) :
    pluck x (fun i u => pluck y (fun j w => f i u j w)) =
    pluck y (fun j w => pluck x (fun i u => f i u j w)) := by
  induction x generalizing f with
  | nil => simp only [pluck,pluck_zero]
  | cons a x ih =>
    simp only [pluck]
    rw [pluck_add y (fun j w => f a x j w)
      (fun j w => pluck x (fun i t => f i (a::t) j w))]
    rw [ih (fun i t j w => f i (a::t) j w)]

theorem mix_right (h : ∀ i j z, L i (M j z) = M j (L i z)) (x y : List P) (j : P) :
    mix L M K v x (j::y) =
    M j (mix L M K v x y) + pluck x (fun i t => K i j • mix L M K v t y) := by
  induction x generalizing y with
  | nil => rw [mix,mix,chain,pluck,add_zero]
  | cons i x ih =>
    rw [mix,mix,pluck,pluck]
    simp only [ih,map_add,linear_pluck,map_smul,h]
    simp only [mix,smul_add,pluck_smul,pluck_add]
    rw [pluck_interchange y x
      (fun k a l b => K i k • K l j • mix L M K v b a)]
    simp_rw [show ∀ k l (z:A), K i k • K l j • z = K l j • K i k • z from
      fun _ _ z => smul_comm _ _ (z:A)]
    abel

theorem mix_swap (h : ∀ i j z, L i (M j z) = M j (L i z)) (x y : List P) :
    mix L M K v x y = mix M L (fun j i => K i j) v y x := by
  induction x generalizing y with
  | nil => rw [mix,mix_empty]
  | cons i x ih =>
    rw [mix,mix_right M L _ _ (fun j l z => (h l j z).symm)]
    simp_rw [ih]

def factor (s : P → R) (x : List P) := (x.map s).prod

@[simp] lemma factor_nil (s : P → R) : factor s [] = 1 := rfl
@[simp] lemma factor_cons (s : P → R) (i : P) (x : List P) :
    factor s (i::x) = s i * factor s x := rfl

theorem factor_height (e : P → ℕ) (z : R) (x : List P) :
    factor (fun i => z^(e i)) x = z^(height e x) := by
  induction x with
  | nil => simp
  | cons i x ih => rw [factor_cons,height_cons,ih,pow_add]

theorem chain_scale (s : P → R) (x : List P) :
    chain (fun i => s i • L i) v x = factor s x • chain L v x := by
  induction x with
  | nil => simp [chain]
  | cons i x ih =>
    rw [chain,chain,LinearMap.smul_apply,ih,map_smul,smul_smul,factor_cons]

theorem mix_scale (s t : P → R) (x y : List P) :
    mix (fun i => s i • L i) (fun j => t j • M j)
      (fun i j => s i*t j*K i j) v x y =
      (factor s x*factor t y) • mix L M K v x y := by
  induction x generalizing y with
  | nil => rw [mix,mix,factor_nil,one_mul,chain_scale]
  | cons i x ih =>
    rw [mix,mix,smul_add,pluck_smul]
    simp only [ih,LinearMap.smul_apply,map_smul,smul_smul,factor_cons]
    congr 1
    · congr 1; ring
    apply pluck_congr
    intro j w _ hp
    have hh : factor t y = t j * factor t w := (hp.map _).prod_eq
    rw [hh]
    congr 1
    ring

#print axioms mix_swap
#print axioms mix_scale
end
end Rectangles.Grid
