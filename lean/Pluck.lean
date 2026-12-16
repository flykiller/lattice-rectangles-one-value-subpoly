import FieldImports

/- Choose one distinguished occurrence from a list of parts. Repeated
   parts remain distinguishable. The result is additive in the kernel. -/
namespace Rectangles.Grid
open Finset
noncomputable section
variable {I A B : Type} [AddCommMonoid A] [AddCommMonoid B]

def pluck : List I → (I → List I → A) → A
  | [],_ => 0
  | x::xs,f => f x xs + pluck xs (fun y ys => f y (x::ys))

lemma pluck_map (g : A →+ B) (v : List I) (f : I → List I → A) :
    g (pluck v f) = pluck v (fun i l => g (f i l)) := by
  induction v generalizing f with
  | nil => simp [pluck]
  | cons x v ih => rw [pluck,pluck,map_add,ih]

lemma pluck_add (v : List I) (f g : I → List I → A) :
    pluck v (fun i l => f i l + g i l) = pluck v f + pluck v g := by
  induction v generalizing f g with
  | nil => simp [pluck]
  | cons x v ih =>
    rw [pluck,pluck,pluck,ih (fun i l => f i (x::l)) (fun i l => g i (x::l))]
    ac_rfl

lemma pluck_congr {f g : I → List I → A} (v : List I)
    (h : ∀ i w, i ∈ v → v.Perm (i::w) → f i w = g i w) :
    pluck v f = pluck v g := by
  induction v generalizing f g with
  | nil => rfl
  | cons x v ih =>
    rw [pluck,pluck,h x v (by simp) (List.Perm.refl _)]
    congr 1
    apply ih
    intro i w hi hperm
    exact h i (x::w) (by simp [hi]) ((hperm.cons x).trans (List.Perm.swap _ _ _))

lemma pluck_zero (v : List I) : pluck v (fun _ _ => (0:A)) = 0 := by
  induction v with
  | nil => rfl
  | cons _ v ih => rw [pluck,ih,add_zero]

lemma pluck_eq_zero (v : List I) (f : I → List I → A)
    (h : ∀ i w, i ∈ v → v.Perm (i::w) → f i w = 0) : pluck v f = 0 :=
  (pluck_congr (g:=fun _ _ => 0) v h).trans (pluck_zero v)

lemma pluck_apply {I J : Type} (v : List I) (f : I → List I → J → A) (j : J) :
    pluck v f j = pluck v (fun i w => f i w j) := by
  induction v generalizing f with
  | nil => rfl
  | cons x v ih => rw [pluck,pluck,Pi.add_apply,ih]

variable {R : Type} [CommRing R]

lemma pluck_mul (r : R) (v : List I) (f : I → List I → R) :
    r * pluck v f = pluck v (fun i l => r * f i l) :=
  pluck_map (AddMonoidHom.mulLeft r) v f

lemma pluck_smul [Module R A] (r : R) (v : List I) (f : I → List I → A) :
    r • pluck v f = pluck v (fun i l => r • f i l) := by
  induction v generalizing f with
  | nil => simp [pluck]
  | cons x v ih => rw [pluck,pluck,smul_add,ih]

def height (e : I → ℕ) (u : List I) : ℕ := (u.map e).sum

@[simp] lemma height_nil (e : I → ℕ) : height e [] = 0 := rfl
@[simp] lemma height_cons (e : I → ℕ) (i : I) (u : List I) :
    height e (i::u) = e i + height e u := rfl

lemma height_perm (e : I → ℕ) {u v : List I} (h : u.Perm v) :
    height e u = height e v := (h.map _).sum_eq

end
end Rectangles.Grid
