import Transitions

namespace Rectangles.Grid
open Finset
noncomputable section

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
  (w : ℕ) (e : I → ℕ) (z : R) (a : ℚ →+* R)

def cube (I : Type) [Fintype I] [DecidableEq I] (w : ℕ) : Finset (Bag I) :=
  Fintype.piFinset (fun _ => range (w+1))

theorem mem_cube {w : ℕ} {u : Bag I} : u ∈ cube I w ↔ ∀ i, u i ≤ w := by
  simp [cube,Fintype.mem_piFinset]

def bounded (g : Bag I → ℚ) := ∀ u, g u ≠ 0 → u ∈ cube I w

lemma matrix_bounded {P : Type} (C B : P → I → ℚ) (p : List P) (s : Bag I)
    (h : ∀ i, s i+p.length ≤ w) :
    bounded w (fun u => matrix C B p u s) := by
  intro u hu
  exact mem_cube.mpr fun i => (matrix_support C B p u s hu i).trans (h i)

def link (f g : Bag I → ℚ) : R :=
  ∑ t ∈ cube I w, (a (f t * g t / fac t)) * z^(mass e t)

lemma link_left (f h g : Bag I → ℚ) :
    link w e z a (f+h) g = link w e z a f g + link w e z a h g := by
  simp only [link,Pi.add_apply,add_mul,add_div,map_add,sum_add_distrib]

lemma link_right (f g h : Bag I → ℚ) :
    link w e z a f (g+h) = link w e z a f g + link w e z a f h := by
  simp only [link,Pi.add_apply,mul_add,add_div,map_add,add_mul,sum_add_distrib]

lemma link_smul (c : ℚ) (f g : Bag I → ℚ) :
    link w e z a (c • f) g = a c * link w e z a f g := by
  simp only [link,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [mul_assoc c, mul_div_assoc, map_mul, mul_assoc]

lemma link_comm (f g : Bag I → ℚ) : link w e z a f g = link w e z a g f := by
  apply sum_congr rfl
  intro i _
  rw [mul_comm (f i)]

def join (f : Bag I → ℚ) : (Bag I → ℚ) →+ R where
  toFun := link w e z a f
  map_zero' := by simp [link]
  map_add' := link_right _ _ _ _ _

lemma link_vacuum (t : Bag I) (g : Bag I → ℚ) (hb : bounded w g) :
    link w e z a (vacuum t) g = a (g t)*z^(mass e t) := by
  by_cases ht : t ∈ cube I w
  · rw [link,sum_eq_single_of_mem t ht]
    · have hfac := (fac_pos t).ne'
      rw [vacuum,ite_eq_left rfl,mul_comm (fac t),mul_div_cancel_right₀ _ hfac]
    · intro u _ hu
      simp [vacuum,Ne.symm hu]
  · have hh : g t = 0 := by_contra fun he => ht (hb _ he)
    rw [hh,map_zero,zero_mul,link]
    apply sum_eq_zero
    intro u hu
    have htu : t ≠ u := fun h => ht (h.symm ▸ hu)
    simp [vacuum,htu]

lemma shift_sum (j : I) (F : Bag I → R) (h0 : ∀ b, b j=0 → F b=0)
    (hg : ∀ b, F b ≠ 0 → b ∈ cube I w) :
    ∑ b ∈ cube I w, F b = ∑ b ∈ cube I w, F (up b j) := by
  let S := (cube I w).filter (fun b => 0 < b j)
  let T := (cube I w).filter (fun b => up b j ∈ cube I w)
  have he : ∑ b ∈ S, F b = ∑ b ∈ T, F (up b j) := by
    refine sum_bij' (fun b _ => down b j) (fun b _ => up b j) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨mem_cube.mpr ?_,by rw [up_down b j hb2]; exact hb1⟩
      intro i
      exact (Nat.sub_le _ _).trans (mem_cube.mp hb1 i)
    · intro b hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).2,by simp⟩
    · exact fun b hb => up_down b j (mem_filter.mp hb).2
    · intro b _; simp
    · intro b hb; rw [up_down b j (mem_filter.mp hb).2]
  have hl : ∑ b ∈ S, F b = ∑ b ∈ cube I w, F b := by
    apply sum_subset (filter_subset _ _)
    intro b hb hn
    exact h0 b (Nat.eq_zero_of_not_pos (fun h => hn (mem_filter.mpr ⟨hb,h⟩)))
  have hr : ∑ b ∈ T, F (up b j) = ∑ b ∈ cube I w, F (up b j) := by
    apply sum_subset (filter_subset _ _)
    intro b hb hn
    by_contra hne
    exact hn (mem_filter.mpr ⟨hb,hg _ hne⟩)
  rw [← hl,← hr,he]

lemma link_shift (j : I) (f g : Bag I → ℚ) (hg : bounded w g) :
    link w e z a (hit j f) g =
      z^(e j)*link w e z a f (fun u => g (up u j)) := by
  rw [link,shift_sum w j]
  · rw [link,mul_sum]
    apply sum_congr rfl
    intro b _
    rw [hit,up_same,down_up,fac_up,mass_up,pow_add,Nat.cast_add,Nat.cast_one]
    have hc : ((b j:ℚ)+1)*f b*g (up b j) / (((b j:ℚ)+1)*fac b) =
        f b*g (up b j)/fac b := by
      rw [mul_assoc]
      exact mul_div_mul_left _ _ (by positivity)
    rw [hc]
    ring
  · intro b hb; simp [hit,hb]
  · intro b hn
    apply hg
    intro he
    simp [he] at hn

#print axioms link_shift
end
end Rectangles.Grid
