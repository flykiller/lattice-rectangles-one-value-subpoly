import BinaryLocal

namespace Rectangles.Grid.Binary
open Filter Finset Rectangles.Subpower
open scoped Classical Topology
noncomputable section

def pageBits (s : Attempt) (n : ℕ) := (3*clock n)*(rows s n)^2

variable {s : Attempt} {H A C : ℝ}

theorem span_small (hr : PartitionLaw A C) :
    ∀ᶠ n in atTop, ∀ a b, a ≤ bits n → b ≤ bits n →
      span (level a) (level b) + 1 ≤ 2^(3*clock n) := by
  obtain ⟨D,hD,h⟩ := loss_bound hr
  let L := 2*lossCoeff D+A
  have ha := hr.factor
  have hl : 0 ≤ L := by unfold L lossCoeff; positivity
  have ht : Tendsto (fun n => (bits n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp bits_top
  filter_upwards [ht.eventually (eventually_ge_atTop (17+4*L))] with n hn a b hu hv
  have hb : (1:ℝ) ≤ bits n := by exact_mod_cast bits_pos n
  have he (i : ℕ) (hi : i ≤ bits n) : (level i:ℝ) ≤ (4+L)*(bits n:ℝ)^2 := by
    have hh := level_sq hr (t:=1) le_rfl hD h i
    have hx : (i:ℝ)^2 ≤ (bits n:ℝ)^2 := by gcongr
    have hm := le_mul_of_one_le_right hl (show 1 ≤ (bits n:ℝ)^2 from one_le_pow₀ hb)
    norm_num only [div_one,one_pow,mul_one] at hh
    change A*level i ≤ 4*(i:ℝ)^2 + L at hh
    linarith only [hh,hx,hm,le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (level i)) ha]
  have hc : 2*((level a:ℝ)+(level b:ℝ))+1 ≤ (bits n:ℝ)^3 := by
    linarith only [he a hu,he b hv,one_le_pow₀ hb (n:=2),
      mul_le_mul_of_nonneg_right hn (sq_nonneg (bits n:ℝ))]
  have hh : bits n ≤ 2^clock n := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  rw [mul_comm 3,pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left hh 3)
  unfold span
  exact_mod_cast hc

lemma link_bound {N R S : ℕ} (u : Position N R S) (g : BitGraph N)
    (a b : Fin R) (i j : Fin S) (hg : Loopless g) :
    link u g a b i j ≤ maxPin g :=
  (wire_pin g hg _ _).trans (Finset.le_sup (f:=pins g) (mem_univ _))

lemma slice_bound {N R S : ℕ} (g : BitGraph N) (hn : N=R*S) (hg : Loopless g)
    (i : ((layout g hn).slices g).J) (r : Bool) :
    ((layout g hn).slices g).width i r ≤ maxPin g := by
  let u := layout g hn
  obtain ⟨t,j⟩ := i
  have hp : proper t := by
    by_contra ht
    have hz := empty_bad (layout g hn) g t ht
    have := j.isLt
    omega
  rw [whole]
  have hh := diagonal_eq u g ⟨t.1,hp.1⟩ ⟨t.2,hp.2⟩ r
  change (u.slices g).length t r = _ at hh
  apply hh.le.trans
  rw [diagonal]
  split <;> exact link_bound _ _ _ _ _ _ hg

lemma card_sites {N R S : ℕ} (g : BitGraph N) (hn : N=R*S) :
    Fintype.card (((layout g hn).slices g).J) ≤ N^2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  apply le_trans (sum_le_sum (s:=univ) (fun t _ => one_piece g hn t))
  rw [sum_const,card_univ,smul_eq_mul,mul_one]
  simp only [CellTag,Fintype.card_prod,Fintype.card_fin]
  rw [hn]
  exact le_of_eq (by ring)

lemma local_small (ha : Complete s) : ∀ᶠ n in atTop, localBits s n ≤ bits n := by
  filter_upwards [(local_limit ha).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with n hn
  rw [div_lt_iff₀ (scale_pos n),one_mul] at hn
  exact_mod_cast hn.le.trans (scale_le n)

theorem page_fit (ha : Complete s) (hH : 0 ≤ H) (h : CrossBound H)
    (hr : PartitionLaw A C) :
    ∀ᶠ n in atTop, ∀ j (g : BitGraph (side s n^j)), Reach s n j g →
      Fintype.card (Sheets (side s n) j g) ≤ 2^pageBits s n := by
  filter_upwards [span_small hr,surrounding_fit ha hH h,local_small ha,large_branch ha]
    with n hs he hl hn j g hg
  have hm : maxPin g ≤ bits n := (le_max_left _ _).trans ((he j g hg).trans hl)
  obtain ⟨x,z,k,hh⟩ := hg
  have hi := (hh.height hn.2.1).2.1
  have hg' := hh.loopless (fun e => e.1.property)
  let u := layout g (factor (side s n) j)
  let w := u.slices g
  have hb (i : w.J) (r : Bool) : w.width i r ≤ bits n :=
    (slice_bound _ _ hg' i r).trans hm
  have hc : Fintype.card w.J ≤ rows s n ^ 2 :=
    (card_sites g _).trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (side_pos s n) hi) _)
  change Fintype.card (∀ i : w.J,
    Fin (span (level (w.width i true)) (level (w.width i false)) + 1)) ≤ _
  rw [Fintype.card_pi]
  apply le_trans (Finset.prod_le_prod (fun i _ =>
    (Fintype.card_fin _).le.trans (hs _ _ (hb i true) (hb i false))))
  rw [prod_const,card_univ,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc)

#print axioms span_small
#print axioms page_fit
end
end Rectangles.Grid.Binary
