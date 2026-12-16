import Triangle
import Reversal

/- The dual change of basis is triangular after scalar contraction.
   Lists are allowed in any order, with permutations representing the
   same partition of a fixed weight. -/
namespace Rectangles.Grid
open Finset
noncomputable section

def dress : List ℕ → (List ℕ → ℚ) → ℚ
  | [],f => f []
  | m::x,f => ∑ i ∈ range (m+1), wt m i * dress x (fun p => f (i::p))

lemma dress_add (x : List ℕ) (f g : List ℕ → ℚ) :
    dress x (fun p => f p + g p) = dress x f + dress x g := by
  induction x generalizing f g with
  | nil => rfl
  | cons m x ih =>
    rw [dress,dress,dress,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_add,← ih (fun p => f (i::p)) (fun p => g (i::p))]

lemma dress_mul (x : List ℕ) (c : ℚ) (f : List ℕ → ℚ) :
    dress x (fun p => c * f p) = c * dress x f := by
  induction x generalizing f with
  | nil => rfl
  | cons m x ih =>
    rw [dress,dress,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ih (fun p => f (i::p)),mul_left_comm]

def dressMap (x : List ℕ) : (List ℕ → ℚ) →+ ℚ where
  toFun := dress x
  map_zero' := by
    have hh := dress_mul x 0 0
    simp only [zero_mul] at hh
    exact hh
  map_add' := dress_add x

lemma dress_pluck (x y : List ℕ) (f : List ℕ → ℕ → List ℕ → ℚ) :
    dress x (fun p => pluck y (f p)) =
    pluck y (fun i r => dress x (fun p => f p i r)) := by
  have hh := pluck_map (dressMap x) y (fun i r p => f p i r)
  have he : pluck y (fun i r p => f p i r) = fun p => pluck y (f p) := by
    funext p
    rw [pluck_apply]
  rw [he] at hh
  exact hh

lemma initial_match (m : ℕ) (x y : List ℕ) :
    dress (m::x) (fun u => mates u y) =
    pluck y (fun j v => ((j:ℚ)+1)*j.choose m*dress x (fun p => mates p v)) := by
  rw [dress]
  have hh (i : ℕ) : dress x (fun p => mates (i::p) y) =
      pluck y (fun j l => loss i j * dress x (fun p => mates p l)) := by
    simp only [mates]
    rw [dress_pluck x y (fun p j l => loss i j * mates p l)]
    simp_rw [dress_mul]
  simp_rw [hh,pluck_mul]
  induction y with
  | nil => simp [pluck]
  | cons j y ih =>
    simp only [pluck,sum_add_distrib]
    congr 1
    · simp_rw [← mul_assoc,← sum_mul,triangle]
    · have hp (f : ℕ → List ℕ → ℚ) :
          (∑ i ∈ range (m+1), pluck y (fun q v => wt m i * (loss i q*f q v))) =
          pluck y (fun q v => ((q:ℚ)+1)*q.choose m*f q v) := by
        classical
        have hsum (s : Finset ℕ) : (∑ i ∈ s, pluck y (fun q v => wt m i*(loss i q*f q v))) =
            pluck y (fun q v => ∑ i ∈ s, wt m i*(loss i q*f q v)) := by
          induction s using Finset.induction_on with
          | empty => simp only [sum_empty,pluck_zero]
          | @insert i t hi ht =>
            simp only [sum_insert hi,ht,pluck_add]
        rw [hsum]
        simp_rw [← mul_assoc,← sum_mul,triangle]
      exact hp (fun _ v => dress x (fun p => mates p (j::v)))

def multiplicity : List ℕ → ℕ
  | [] => 1
  | m::x => (x.count m+1)*(m+1)*multiplicity x

theorem multiplicity_pos (x : List ℕ) : 0 < multiplicity x := by
  induction x with
  | nil => exact Nat.one_pos
  | cons m x ih => rw [multiplicity]; positivity

lemma count_pluck (m : ℕ) (y : List ℕ) (c : ℚ) :
    pluck y (fun j _ => if j=m then c else 0) = (y.count m:ℚ)*c := by
  induction y with
  | nil => simp [pluck]
  | cons j y ih =>
    by_cases h : j=m
    · subst j; simp [pluck,ih,add_mul,add_comm]
    · simp [pluck,ih,h]

theorem diagonal (x y : List ℕ) (h : height energy y ≤ height energy x) :
    dress x (fun u => mates u y) = if x.Perm y then (multiplicity x:ℚ) else 0 := by
  induction x generalizing y with
  | nil => cases y <;> simp [dress,mates,multiplicity]
  | cons m x ih =>
    rw [initial_match]
    have he (j : ℕ) (v : List ℕ) (hp : y.Perm (j::v)) :
        ((j:ℚ)+1)*j.choose m*dress x (fun p => mates p v) =
        if j=m then (if (m::x).Perm y then ((m:ℚ)+1)*(multiplicity x:ℚ) else 0) else 0 := by
      have hy := height_perm energy hp
      rw [height_cons,energy] at hy
      rw [height_cons,energy] at h
      by_cases hj : j < m
      · simp [Nat.choose_eq_zero_of_lt hj,hj.ne]
      rw [ih v (by omega)]
      by_cases hjm : j=m
      · subst j
        have ht : (m::x).Perm y ↔ x.Perm v :=
          ⟨fun hx => (hx.trans hp).cons_inv,fun hx => (hx.cons m).trans hp.symm⟩
        simp [ht,mul_ite]
      · have hv : ¬x.Perm v := fun hv => by have := height_perm energy hv; omega
        simp [hjm,hv]
    rw [pluck_congr y (fun j v _ hp => he j v hp),count_pluck]
    split
    next hx =>
      have hc := hx.count_eq m
      rw [← hc,List.count_cons_self,multiplicity]
      push_cast
      ring
    next => rw [mul_zero]

#print axioms diagonal
end
end Rectangles.Grid
