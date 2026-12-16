import BinaryFits
import BinaryCatalogue

namespace Rectangles.Grid.Binary
open Finset Cube Cube.Drawing Grid.Fast
open scoped Classical
noncomputable section

variable {m : ℕ} (b : SquareBlock m) (g : BitGraph (2^m))

def permitted (W : ℕ) :=
  ∃ d : Drawing g m, d.pos = positions m ∧ d.possible W

lemma winner (hm : 1 < m) (hp : ∃ W, permitted g W) :
    ∃ (t : g.MergeTree univ) (a : ℕ),
      TreeWork t (2^m-1) a ∧
      ∀ W, permitted g W → a ≤ (2^m-1)*allowance b W (2^depthBits b W) := by
  obtain ⟨d,_,hd⟩ := Nat.find_spec hp
  obtain ⟨t,a,hw,ha⟩ := d.witness b hm hd
  refine ⟨t,a,hw,fun W h => ha.trans ?_⟩
  exact Nat.mul_le_mul_left _ (allowance_mono b (Nat.find_min' hp h))

def plan : g.MergeTree univ :=
  if h : 1 < m ∧ ∃ W, permitted g W then (winner b g h.1 h.2).choose
  else (BitGraph.MergeTree.exists_order _).some

def costCap (b : SquareBlock m) (W : ℕ) := (2^m-1)*allowance b W (2^depthBits b W)

lemma plan_cost (hm : 1 < m) {W : ℕ} (hw : permitted g W) :
    ∃ a : ℕ, TreeWork (plan b g) (2^m-1) a ∧ a ≤ costCap b W := by
  have he : 1 < m ∧ ∃ w, permitted g w := ⟨hm,W,hw⟩
  rw [plan,dite_eq_left he]
  obtain ⟨a,ht,h⟩ := (winner b g he.1 he.2).choose_spec
  exact ⟨a,ht,h _ hw⟩

theorem plan_definitive (hm : 1 < m) (d : Drawing g m) (hp : d.pos=positions m)
    {Y δ : ℝ} {q W : ℕ} [NeZero q] (hY : 0 < Y)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) (hs : 81*(q:ℝ)*(1+δ) ≤ m*δ)
    (hq : 41472 ≤ (q:ℝ)*δ^2)
    (he : (((2^m:ℕ):ℝ))*sumSq g/2 ≤ m*Y^2)
    (hw : (1+2*δ)/2*Y ≤ W) :
    (plan b g).solve = g.value ∧
      ∃ a : ℕ, TreeWork (plan b g) (2^m-1) a ∧ a ≤ costCap b W := by
  have h := d.width_attained (by omega) hY hd hu hs hq he hw
  exact ⟨(plan b g).solve_exact,plan_cost b g hm ⟨d,hp,h⟩⟩

#print axioms winner
#print axioms plan_definitive
end
end Rectangles.Grid.Binary
