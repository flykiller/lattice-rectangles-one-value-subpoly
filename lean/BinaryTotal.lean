import BinaryBilling

namespace Rectangles.Grid.Binary
open Filter Finset
open scoped Classical
noncomputable section

lemma reach_step {s : Attempt} {n i j : ℕ} {g : BitGraph (side s n^j)}
    {v : BitGraph (side s n^i)} (hg : Reach s n j g)
    (step : ∀ x k, Visit (side s n) (depth s n) x k j g →
      Visit (side s n) (depth s n) x (k+1) i v) :
    Reach s n i v := by
  obtain ⟨x,z,k,hh⟩ := hg
  exact ⟨x,z,k+1,step _ k hh⟩

lemma to_terminal {s : Attempt} {n : ℕ} {g : BitGraph (side s n^1)}
    (hg : Reach s n 1 g) :
    Terminal s n ((pow_one (side s n)) ▸ g) := by
  unfold Terminal
  have hinv {a b : ℕ} (h : a=b) (v : BitGraph a) :
      (h.symm ▸ (h ▸ v : BitGraph b) : BitGraph a) = v := by subst b; rfl
  rwa [hinv]

lemma bound_page {p n j : ℕ} {s : Attempt} {H : ℝ} {a b x y : ℕ}
    (ha : a ≤ localBits s n) (hb : b ≤ localBits s n)
    (hx : x ≤ 2^(3*a))
    (hy : y ≤ 2^(coreBits p s H n+(pageBits s n+2)*j)) :
    stamp p (clock n) (a+b)*(1+x)+y ≤ 2^(coreBits p s H n+(pageBits s n+2)*j+1) := by
  have hh := pay_item (p:=p) (t:=clock n) ha hb hx
  exact pay_add hh hy (by unfold coreBits; omega) le_rfl

variable {s : Attempt} {H A C : ℝ} {p n : ℕ}

lemma grid_cost (hd : 0 < depth s n) (hl : LeafCap p s H n)
    (hs : ∀ j (g : BitGraph (side s n^j)), Reach s n j g →
      surrounding (side s n) j g ≤ localBits s n)
    (hp : ∀ j (g : BitGraph (side s n^j)), Reach s n j g →
      Fintype.card (Sheets (side s n) j g) ≤ 2^pageBits s n)
    (b : Book (axes s n)) (hb : b.short (clock n)) :
    ∀ j (g : BitGraph (side s n^j)), Reach s n j g →
      gridCost p (clock n) b j g ≤ 2^(coreBits p s H n+(pageBits s n+2)*j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro g hg
    have hj : 0 < j := by
      obtain ⟨x,z,k,hh⟩ := hg
      exact (hh.height hd).1
    have he : Loopless g := by
      obtain ⟨x,z,k,hh⟩ := hg
      exact hh.loopless (fun e => e.1.property)
    erw [gridCost.eq_1]
    by_cases hj' : j=1
    · subst j
      rw [dite_eq_left rfl]
      exact (hl b hb _ (to_terminal hg)).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hj1 : 1 < j := by omega
    rw [dite_eq_right hj',ite_eq_right hj.ne']
    dsimp only
    have hw := hs j g hg
    have hu := stamp_mono p (clock n) (hw.trans (show localBits s n ≤ 2*localBits s n by omega))
    refine pay_add hu (pay_many (hp j g hg)
      (b:=coreBits p s H n+(pageBits s n+2)*(j-1)+1) ?_) ?_ ?_
    · intro a
      split
      next h =>
        have hv : Reach s n (j/2) (rowChild (side s n) j g a) :=
          reach_step hg (fun _ _ h' => .row h' hj1 a h)
        have hw' := (le_max_left _ _).trans (hs _ _ hv)
        have hr := ih _ (by omega) _ hv
        refine bound_page hw hw' (row_cap g he hj1) (hr.trans ?_)
        exact Nat.pow_le_pow_right (by decide)
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
      next h =>
        have hv : Reach s n (j-j/2) (colChild (side s n) j g a) :=
          reach_step hg (fun _ _ h' => .col h' hj1 a h)
        have hw' := (le_max_left _ _).trans (hs _ _ hv)
        have hr := ih _ (by omega) _ hv
        refine bound_page hw hw' (col_cap g he hj1) (hr.trans ?_)
        exact Nat.pow_le_pow_right (by decide)
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
    · unfold coreBits
      omega
    · have h : (pageBits s n+2)*j = (pageBits s n+2)*(j-1)+(pageBits s n+2) := by
        conv_lhs => rhs; rw [← Nat.sub_add_cancel hj]
        ring
      omega

theorem work_bound (ha : Complete s) (hH : 0 ≤ H) (h : CrossBound H)
    (hr : PartitionLaw A C) (p : ℕ) :
    ∀ᶠ n in atTop, ∀ b : Book (axes s n), b.short (clock n) →
      work p s n b ≤ 2^(totalBits p s H n) := by
  filter_upwards [large_branch ha,terminal_cost ha hH h p,surrounding_fit ha hH h,
    page_fit ha hH h hr] with n hh hl hs hp b hb
  let L := coreBits p s H n + (nodeBits s n + clock n)
  let c := fee p (clock n) (rowBits s n)
  have he (x : HistoryAt s n) (z : LastAt s n) :
      stamp p (clock n) (rowBits s n) +
        gridCost p (clock n) b (depth s n) (Fold.complete n x z) ≤ 2^(L+c+1) := by
    have hu := grid_cost hh.2.1 hl hs hp b hb _ (Fold.complete n x z) ⟨x,z,0,.start⟩
    have hw : (pageBits s n+2)*depth s n ≤ nodeBits s n+clock n := by
      apply (Nat.mul_le_mul_left _ (depth_le s n)).trans
      unfold nodeBits
      exact le_of_eq (by ring)
    exact pay_add (a:=c) le_rfl hu (by omega) (by unfold L; omega)
  rw [work]
  refine pay_add (stamp_mono p _ (Nat.zero_le (rowBits s n)))
    (b:=outerBits s n+(L+c+1)) ?_ ?_ ?_
  · apply (sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) (fun z _ => he x z))).trans
    rw [sum_const,sum_const,card_univ,card_univ,smul_eq_mul,smul_eq_mul,← mul_assoc,pow_add 2 (outerBits s n)]
    exact Nat.mul_le_mul_right _ (outer_count s n)
  · unfold totalBits
    omega
  · unfold totalBits L c
    omega

#print axioms grid_cost
#print axioms work_bound
end
end Rectangles.Grid.Binary
