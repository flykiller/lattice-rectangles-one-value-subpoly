import BinaryLeading

namespace Rectangles.Grid.Binary
open Filter Finset Real Cube Cube.Drawing
open scoped Topology Classical
noncomputable section

/-- A single order is fixed by the mathematical evaluator.
    Its bound applies to each summand in the actual converted graph. -/
def Planned {m : ℕ} (b : Book m) (g : BitGraph (2^m)) (T : ℕ) :=
  (b.library.order (2^m) g).solve = g.value ∧
  ∃ a : ℕ, TreeWork (b.library.order (2^m) g) (2^m-1) a ∧ a ≤ 2^T

variable {s : Attempt} {H : ℝ}

def GoodCube (s : Attempt) (H : ℝ) (n : ℕ) (g : BitGraph (side s n)) :=
  (side s n:ℝ)*sumSq g/2 ≤ cubeCoeff s H n * massUnit s n

theorem all_orders (ha : Complete s) (H : ℝ) :
    ∀ᶠ n in atTop, ∀ b : Book (axes s n), b.short (clock n) →
      ∀ (v : BitGraph (side s n)) (d : Drawing v (axes s n)),
        d.pos=positions (axes s n) → GoodCube s H n v →
        Planned b v (treeBits s H n) := by
  filter_upwards [tree_fits ha H,
    (axes_top ha).eventually (eventually_gt_atTop 1),
    (sizeQ_top.comp (axes_top ha)).eventually (eventually_ge_atTop 41472),
    (cube_limit ha H).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 96))]
    with n ht hm hq hy b hb v d hp he
  let m := axes s n
  let Y := √(cubeCoeff s H n) * scaleU n
  have hY : 0 < Y := mul_pos (sqrt_pos_of_pos hy) (scale_pos _)
  have he' : (side s n:ℝ)*sumSq v/2 ≤ (m:ℝ)*Y^2 := by
    unfold Y m
    rw [mul_pow,sq_sqrt hy.le]
    unfold GoodCube massUnit at he
    linarith only [he]
  have hw : (1+2*slack m)/2 * Y ≤ sizeW s H n := by
    unfold Y
    rw [← mul_assoc]
    exact Nat.le_ceil _
  have hq' : 41472 ≤ sizeQ m := hq
  have : NeZero (sizeQ m) := ⟨by omega⟩
  obtain ⟨hd,hu,hs,hq''⟩ := slack_bounds hq'
  obtain ⟨hx,a,htree,hi⟩ := plan_definitive b.block v hm d hp hY hd hu hs hq'' he' hw
  unfold Planned
  rw [b.at_cube v]
  exact ⟨hx,a,htree,hi.trans (ht b hb)⟩

def emptyDrawing {m : ℕ} (g : BitGraph (2^m)) [IsEmpty g.E] : Drawing g m where
  pos := positions m
  axis := isEmptyElim
  diff e := isEmptyElim e

lemma empty_supply (s : Attempt) (n : ℕ) (g : BitGraph (side s n)) [IsEmpty g.E] :
    SupplyBound s n g g 0 := by
  unfold SupplyBound
  rw [show sumSq g = 0 by simp [sumSq],Nat.cast_zero,mul_zero]
  positivity

theorem scheduled (ha : Complete s) (hH : 0 ≤ H) (h : CrossBound H) :
    ∀ᶠ n in atTop, ∀ b : Book (axes s n), b.short (clock n) →
      ∀ (g : BitGraph (side s n)), Terminal s n g →
      ∀ (v : BitGraph (side s n)) t, t ≤ clock n → SupplyBound s n g v t →
      ∀ d : Drawing v (axes s n), d.pos=positions (axes s n) →
        GoodCube s H n v ∧ Planned b v (treeBits s H n) := by
  filter_upwards [all_orders ha H,loaded_cubes ha hH h] with n hh hu b hb g hg v t ht hs d hd
  have he := hu g hg v t ht hs
  exact ⟨he,hh b hb v d hd he⟩

#print axioms all_orders
#print axioms scheduled
end
end Rectangles.Grid.Binary
