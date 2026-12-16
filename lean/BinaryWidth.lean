import BinaryCondition

namespace Rectangles.Grid.Binary
open Finset Cube Fibers
noncomputable section

lemma binary_mass (k : ℕ) : mass Bool (k+1) = 1/2 * mass Bool k := by
  rw [mass,mass,pow_succ,mul_comm,Fintype.card_bool,Nat.cast_ofNat]

lemma early_mass (j : ℕ) (hj : 10 ≤ j) :
    (j:ℝ)^2 * mass Bool (j-1) ≤ 1/4 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [mass]
  | succ j hj ih =>
    have he : j+1-1 = j-1+1 := by omega
    have hg : (10:ℝ) ≤ j := by exact_mod_cast hj
    have hl : ((j:ℝ)+1)^2 * (1/2) ≤ (j:ℝ)^2 := by nlinarith
    rw [he,binary_mass,Nat.cast_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hl (mass_pos Bool _).le).trans ih

lemma late_mass (j : ℕ) (hj : 1 ≤ j) :
    (j:ℝ) * mass Bool j ≤ 1/2 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [mass]
  | succ j hj ih =>
    have hg : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hl : ((j:ℝ)+1) * (1/2) ≤ (j:ℝ) := by linarith
    rw [binary_mass,Nat.cast_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hl (mass_pos Bool _).le).trans ih

variable {I : Type} [Fintype I] [DecidableEq I] {f : Fields I} {s H : Finset I} {δ : ℝ}

/-- The bound is simultaneous for the shared index and every external
    index at either endpoint. The active set is the same at both ends. -/
def Narrow (f : Fields I) (s : Finset I) (A : ℝ) :=
  ∀ (u : Finset I), u ⊆ s → u.card < s.card →
    ∀ v, ∑ i ∈ u, packet f s i v ≤ A

theorem early (hd : 0 ≤ δ) (hs : 10 ≤ s.card)
    (ht : ∑ i ∈ s, charge f i ≤ (s.card:ℝ)*(1+δ)) :
    Narrow f s ((1+2*δ)/2) := by
  intro u hu _ v
  have he : ∑ i ∈ u, charge f i ≤ (s.card:ℝ)*(1+δ) :=
    (sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => charge_nonneg f i)).trans ht
  have hh : (∑ i ∈ u, packet f s i v)^2 ≤ (u.card:ℝ) * ∑ i ∈ u, packet f s i v ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq u (fun _ => (1:ℝ)) (fun i => packet f s i v)
  have hc : (u.card:ℝ) ≤ (s.card:ℝ) := by exact_mod_cast card_le_card hu
  have hb : (∑ i ∈ u, packet f s i v)^2 ≤ (1+δ)/4 := by
    calc
      _ ≤ _ := hh
      _ ≤ (s.card:ℝ) * ∑ i ∈ u, charge f i * mass Bool (s.card-1) := by
        exact mul_le_mul hc (sum_le_sum fun i hi => packet_sq f s (hu hi) v)
          (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (s.card:ℝ) * ((∑ i ∈ u, charge f i) * mass Bool (s.card-1)) := by rw [sum_mul]
      _ ≤ (s.card:ℝ) * ((s.card*(1+δ)) * mass Bool (s.card-1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (mass_pos Bool _).le)
          (by positivity)
      _ = (s.card:ℝ)^2 * mass Bool (s.card-1) * (1+δ) := by ring
      _ ≤ _ := by
        simpa only [one_div,inv_mul_eq_div] using
          mul_le_mul_of_nonneg_right (early_mass _ hs) (show 0 ≤ 1+δ by linarith)
  nlinarith

theorem late (hd : 0 ≤ δ) (hH : Reserved f δ H) (hs : s ⊆ H)
    (hj : 2 ≤ s.card) : Narrow f s ((1+2*δ)/2) := by
  intro u hu hc v
  have he : (u.card:ℝ) ≤ ((s.card-1:ℕ):ℝ) := by exact_mod_cast (show u.card ≤ s.card-1 by omega)
  calc
    _ ≤ ∑ _ ∈ u, (1+2*δ)*mass Bool (s.card-1) :=
      sum_le_sum fun _ hi => short_packet hH hs (hu hi) v
    _ = (u.card:ℝ)*((1+2*δ)*mass Bool (s.card-1)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((s.card-1:ℕ):ℝ)*((1+2*δ)*mass Bool (s.card-1)) :=
      mul_le_mul_of_nonneg_right he (mul_nonneg (by positivity) (mass_pos Bool _).le)
    _ = (1+2*δ)*(((s.card-1:ℕ):ℝ)*mass Bool (s.card-1)) := by ring
    _ ≤ _ := by
      simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left
        (late_mass (s.card-1) (by omega)) (show 0 ≤ 1+2*δ by positivity)

def outside (f : Fields I) (s : Finset I) (i : I) (v : I → Bool) :=
  ∑ j ∈ s.erase i, packet f s j v

def cost (f : Fields I) (s : Finset I) (i : I) :=
  if 1 < s.card then
    univ.sup' univ_nonempty fun v => max (packet f s i v) (outside f s i v)
  else 0

theorem cost_le {A : ℝ} (ha : 0 ≤ A) {i : I} (hi : i ∈ s)
    (hn : 1 < s.card → Narrow f s A) : cost f s i ≤ A := by
  unfold cost
  split
  next hj =>
    apply sup'_le
    intro v _
    refine max_le ?_ ?_
    · simpa using hn hj {i} (singleton_subset_iff.mpr hi) (by simpa) v
    · exact hn hj (s.erase i) (erase_subset _ _) (card_erase_lt_of_mem hi) v
  exact ha

#print axioms early_mass
#print axioms late_mass
#print axioms early
#print axioms late
#print axioms cost_le
end
end Rectangles.Grid.Binary
