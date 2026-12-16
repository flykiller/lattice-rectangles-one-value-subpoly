import BinaryWidth
import AxisDP

namespace Rectangles.Grid.Binary
open Finset AxisDP
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {f : Fields I} {s H : Finset I} {δ : ℝ}

lemma remove_largest (hH : Reserved f δ H)
    (ht : ∑ i ∈ s, charge f i ≤ (s.card:ℝ)*(1+δ))
    (hne : ¬ s ⊆ H) :
    ∃ i ∈ s, i ∉ H ∧
      ∑ a ∈ s.erase i, charge f a ≤ ((s.erase i).card:ℝ)*(1+δ) := by
  obtain ⟨i,hi,hu⟩ := exists_max_image (s \ H) (charge f) (sdiff_nonempty.mpr hne)
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
  refine ⟨i,ha,hb,?_⟩
  rcases le_total (charge f i) (1+δ) with hl | hl
  · rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro j hj
    by_cases h : j ∈ H
    · exact (hH.2 j h).1
    exact (hu j (mem_sdiff.mpr ⟨(mem_erase.mp hj).2,h⟩)).trans hl
  · have hc : ((s.erase i).card:ℝ) + 1 = s.card := by
      exact_mod_cast card_erase_add_one ha
    rw [← sum_erase_add _ _ ha,← hc] at ht
    linarith

def Phase (f : Fields I) (δ : ℝ) (H s : Finset I) : Prop :=
  s ⊆ H ∨ (H ⊆ s ∧ ∑ i ∈ s, charge f i ≤ (s.card:ℝ)*(1+δ))

theorem ordering (hd : 0 ≤ δ) (hH : Reserved f δ H) (hs : Phase f δ H s) :
    ∃ t, Valid s t ∧ peak (cost f) s t ≤ (1+2*δ)/2 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hp : 0 ≤ (1+2*δ)/2 := by positivity
    by_cases h : s.Nonempty
    · have step : ∃ i ∈ s, Phase f δ H (s.erase i) ∧ cost f s i ≤ (1+2*δ)/2 := by
        by_cases hl : s ⊆ H
        · obtain ⟨i,hi⟩ := h
          exact ⟨i,hi,Or.inl ((erase_subset _ _).trans hl),cost_le hp hi (late hd hH hl)⟩
        obtain ⟨hh,ht⟩ := hs.resolve_left hl
        have hc := card_lt_card (show H ⊂ s from ⟨hh,hl⟩)
        rw [hH.1] at hc
        obtain ⟨i,hi,hb,hu⟩ := remove_largest hH ht hl
        exact ⟨i,hi,Or.inr ⟨subset_erase.mpr ⟨hh,hb⟩,hu⟩,
          cost_le hp hi (fun _ => early hd hc ht)⟩
      obtain ⟨i,hi,hh,hu⟩ := step
      obtain ⟨t,ht,he⟩ := ih _ (erase_ssubset hi) hh
      exact ⟨i::t,⟨hi,ht⟩,max_le hu he⟩
    · exact ⟨[],not_nonempty_iff_eq_empty.mp h,hp⟩

def trials (s : Finset I) := s.toList.permutations.toFinset

omit [Fintype I] in
theorem trials_iff (s : Finset I) (t : List I) :
    t ∈ trials s ↔ Valid s t := by
  rw [trials,List.mem_toFinset,List.mem_permutations,valid_iff]
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr s.nodup_toList,?_⟩
    ext x
    rw [List.mem_toFinset,h.mem_iff,Finset.mem_toList]
  · rintro ⟨hn,rfl⟩
    exact (List.perm_ext_iff_of_nodup hn (nodup_toList _)).mpr (by simp)

omit [Fintype I] in
theorem trials_nonempty (s : Finset I) : (trials s).Nonempty :=
  ⟨s.toList,by rw [trials,List.mem_toFinset,List.mem_permutations]⟩

def Best (f : Fields I) (t : List I) :=
  Valid univ t ∧ ∀ u, Valid univ u → peak (cost f) univ t ≤ peak (cost f) univ u

theorem best_exists (f : Fields I) : ∃ t, Best f t := by
  obtain ⟨t,ht,hu⟩ := exists_min_image (trials univ) (peak (cost f) univ) (trials_nonempty _)
  exact ⟨t,(trials_iff _ _).mp ht,fun u h => hu u ((trials_iff _ _).mpr h)⟩

theorem peak_bound {q : ℕ} [NeZero q] (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hs : 81*(q:ℝ)*(1+δ) ≤ (Fintype.card I:ℝ)*δ)
    (hq : 41472 ≤ (q:ℝ)*δ^2)
    (ht : ∑ i, charge f i ≤ Fintype.card I)
    {t : List I} (hb : Best f t) :
    peak (cost f) univ t ≤ (1+2*δ)/2 := by
  obtain ⟨H,hH⟩ := reserve hd hu hs hq ht
  have he : ∑ i, charge f i ≤ ((univ : Finset I).card:ℝ)*(1+δ) := by
    rw [card_univ]
    exact ht.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  obtain ⟨u,hv,hw⟩ := ordering hd hH (Or.inr ⟨subset_univ H,he⟩)
  exact (hb.2 u hv).trans hw

#print axioms remove_largest
#print axioms ordering
#print axioms trials_iff
#print axioms best_exists
#print axioms peak_bound
end
end Rectangles.Grid.Binary
