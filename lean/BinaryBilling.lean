import BinaryCharges

namespace Rectangles.Grid.Binary
open Filter Finset Cube
open scoped Classical
noncomputable section

lemma pay_add {x y a b P : ℕ} (hx : x ≤ 2^a) (hy : y ≤ 2^b)
    (ha : a+1 ≤ P) (hb : b+1 ≤ P) : x+y ≤ 2^P := by
  let c := max a b
  have hh : c+1 ≤ P := by unfold c; omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  rw [pow_succ,mul_two]
  exact Nat.add_le_add (hx.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
    (hy.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

lemma pay_many {I : Type} [Fintype I] {f : I → ℕ} {a b : ℕ}
    (hi : Fintype.card I ≤ 2^a) (hf : ∀ i, f i ≤ 2^b) :
    (∑ i, f i) ≤ 2^(a+b) := by
  apply (sum_le_sum (s:=univ) (fun i _ => hf i)).trans
  rw [sum_const,card_univ,smul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ hi

lemma stamp_mono (p t : ℕ) {w v : ℕ} (h : w ≤ v) : stamp p t w ≤ 2^fee p t v :=
  Nat.pow_le_pow_right (by decide) (fee_mono p t h)

lemma pay_item {x y w p t i : ℕ} (hx : x ≤ w) (hy : y ≤ w) {z : ℕ} (hz : z ≤ 2^i) :
    stamp p t (x+y) * (1+z) ≤ 2^(fee p t (2*w)+i+1) := by
  rw [add_assoc,pow_add]
  exact Nat.mul_le_mul (stamp_mono _ _ (by omega)) (pay_add (a:=0) (by simp) hz (by omega) le_rfl)

lemma Book.calls_cube {m : ℕ} (b : Book m) (g : BitGraph (2^m)) (hg : Loopless g)
    (i : (b.calls g hg).I) : Nonempty (Drawing ((b.calls g hg).graph i) m) := by
  revert i
  by_cases h : Nonempty g.E
  · rw [calls,dite_eq_left h]
    intro i
    exact ⟨drawing hg (maximum g hg) (b.byProfile (maximum g hg).profile) i⟩
  · rw [calls,dite_eq_right h]
    have : IsEmpty g.E := not_nonempty_iff.mp h
    intro i
    exact ⟨emptyDrawing g⟩

lemma Terminal.pin_cap {s : Attempt} {n : ℕ}
    (h : ∀ j (g : BitGraph (side s n^j)), Reach s n j g →
      surrounding (side s n) j g ≤ localBits s n)
    {g : BitGraph (side s n)} (hg : Terminal s n g) :
    maxPin g ≤ localBits s n := by
  have hh := (le_max_left _ _).trans (h 1 _ hg)
  have he {a b : ℕ} (h : a=b) (g : BitGraph a) : maxPin (h ▸ g : BitGraph b) = maxPin g :=
    by subst b; rfl
  rwa [he] at hh

def LeafCap (p : ℕ) (s : Attempt) (H : ℝ) (n : ℕ) :=
  ∀ (b : Book (axes s n)), b.short (clock n) → ∀ g, Terminal s n g →
    terminalCost p (clock n) b g ≤ 2^(coreBits p s H n)

theorem terminal_cost {s : Attempt} {H : ℝ} (ha : Complete s)
    (hH : 0 ≤ H) (h : CrossBound H) (p : ℕ) :
    ∀ᶠ n in atTop, LeafCap p s H n := by
  filter_upwards [covered ha hH h,surrounding_fit ha hH h,converted_fit ha H]
    with n hc hs hv
  intro b hb g hg
  have hx := hg.pin_cap hs
  obtain ⟨hi,ha'⟩ := hc b hb g hg
  let q := b.calls g hg.loopless
  have he (i : q.I) :
      singleCost p (clock n) b g (q.graph i) ≤
        2^(fee p (clock n) (2*localBits s n)+treeBits s H n+1) := by
    obtain ⟨d⟩ := b.calls_cube g hg.loopless i
    exact pay_item hx (hv _ d (ha' i).1) (ha' i).2.time
  unfold terminalCost
  erw [dite_eq_left hg.loopless]
  dsimp only
  exact pay_add (stamp_mono p _ (le_trans hx (show localBits s n ≤ 2*localBits s n by omega)))
    (pay_many hi he) (by unfold coreBits; omega) (by unfold coreBits; omega)

#print axioms terminal_cost
end
end Rectangles.Grid.Binary
