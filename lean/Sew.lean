import Link
import Mixer

/- The only change of summation index in the crossing identity is up/down
   of a single part. The bound w ensures that no boundary contribution
   is lost when the second transition is nonzero. -/
namespace Rectangles.Grid
open Finset
noncomputable section

variable {I P R : Type} [Fintype I] [DecidableEq I] [CommRing R]
  (w : ℕ) (e : I → ℕ) (z : R) (a : ℚ →+* R)

theorem link_act (c b : I → ℚ) (f : Table I ℚ) (t : Bag I) (g : Bag I → ℚ)
    (hg : bounded w g) :
    link w e z a (act c b f t) g =
    (∑ i, a (c i) * ((t i:R) * link w e z a (f (down t i)) g)) +
    ∑ i, (a (b i)*z^e i) * link w e z a (f t) (fun u => g (up u i)) := by
  have hh : act c b f t =
      (∑ i, (c i*t i) • f (down t i)) + ∑ j, b j • hit j (f t) := by
    funext s
    simp only [act,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,hit,smul_eq_mul,mul_assoc]
  rw [hh,link_left]
  have hs (h : I → Bag I → ℚ) : link w e z a (∑ i, h i) g =
      ∑ i, link w e z a (h i) g := by
    rw [link_comm]
    simp_rw [link_comm w e z a _ g]
    exact map_sum (join w e z a g) _ _
  rw [hs,hs]
  simp only [link_smul,map_mul,map_natCast,link_shift w e z a _ _ _ hg,mul_assoc]

lemma link_pluck (f : Bag I → ℚ) (p : List P) (G : P → List P → Bag I → ℚ) :
    link w e z a f (pluck p G) = pluck p (fun i l => link w e z a f (G i l)) :=
  pluck_map (join w e z a f) p G

omit [DecidableEq I] in
lemma sum_pluck (p : List P) (g : I → P → List P → R) :
    (∑ i, pluck p (g i)) = pluck p (fun j l => ∑ i, g i j l) := by
  induction p generalizing g with
  | nil => simp [pluck]
  | cons i p ih =>
    simp only [pluck,sum_add_distrib]
    exact congrArg (_+·) (ih (fun x j l => g x j (i::l)))

variable (C B : P → I → ℚ)

theorem link_up_matrix (f : Bag I → ℚ) (y : List P) (s : Bag I) (j : I) :
    link w e z a f (fun u => matrix C B y (up u j) s) =
      (s j:R)*link w e z a f (fun u => matrix C B y u (down s j)) +
      pluck y (fun i l => a (C i j)*link w e z a f (fun u => matrix C B l u s)) := by
  have he : (fun u => matrix C B y (up u j) s) =
      (s j:ℚ) • (fun u => matrix C B y u (down s j)) +
      pluck y (fun i l => C i j • (fun u => matrix C B l u s)) := by
    funext u
    have hh := congrFun (congrFun (matrix_up C B y j) u) s
    simp only [Pi.add_apply,pluck_apply,Pi.smul_apply,hit,smul_eq_mul] at hh ⊢
    exact hh
  have hr (k : ℚ) (g : Bag I → ℚ) : link w e z a f (k • g) = a k*link w e z a f g := by
    rw [link_comm,link_smul,link_comm w e z a g f]
  rw [he,link_right,link_pluck,hr,map_natCast]
  simp only [hr]

def sew (x y : List P) (t s : Bag I) :=
  link w e z a (matrix C B x t) (fun u => matrix C B y u s)

def interaction (i j : P) := ∑ n, a (B i n)*z^(e n)*a (C j n)

def leftOp (i : P) : Table I R →ₗ[R] Table I R :=
  op (fun n => a (C i n)) (fun n => a (B i n)*z^(e n))

def rightOp (i : P) : Table I R →ₗ[R] Table I R :=
  op (fun n => a (C i n)*z^(e n)) (fun n => a (B i n))

theorem sew_cons (x y : List P) (i : P) (t s : Bag I) (h : ∀ j, s j+y.length ≤ w) :
    sew w e z a C B (i::x) y t s =
    leftOp e z a C B i (sew w e z a C B x y) t s +
    pluck y (fun j l => interaction e z a C B i j * sew w e z a C B x l t s) := by
  rw [sew,matrix,op_apply,link_act _ _ _ _ _ _ _ _ _ (matrix_bounded w C B y s h)]
  simp only [link_up_matrix,mul_add,sum_add_distrib,pluck_mul]
  rw [sum_pluck y (fun n j l =>
    a (B i n)*z^(e n)*(a (C j n)*link w e z a (matrix C B x t) (fun u => matrix C B l u s)))]
  simp only [leftOp,op_apply,act,sew,hit,interaction,sum_mul,mul_assoc,add_assoc]

#print axioms sew_cons
end
end Rectangles.Grid
