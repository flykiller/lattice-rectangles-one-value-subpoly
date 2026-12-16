import BinaryTree
import BinaryRounding

namespace Rectangles.Grid.Cube.Drawing
open Binary Finset AxisDP Fast
open scoped Classical
noncomputable section

variable {n m : ℕ} {g : BitGraph n} (d : Drawing g m)

/-- An integer test for an order. The last join uses an inner product. -/
def Fits (W : ℕ) : Finset (Fin m) → List (Fin m) → Prop
  | s, [] => s=∅
  | s, i::is => i ∈ s ∧
      (1 < s.card → ∀ x, Shape g (d.arm s i x false) (d.arm s i x true) W) ∧
      Fits W (s.erase i) is

def possible (W : ℕ) := ∃ t ∈ trials (univ : Finset (Fin m)), d.Fits W univ t

variable {s : Finset (Fin m)} {t : List (Fin m)} {Y L δ : ℝ} {W P : ℕ}

lemma fits_peak (hY : 0 < Y) (hw : L*Y ≤ W) (ht : Valid s t)
    (hx : peak (cost (d.fields Y)) s t ≤ L) : d.Fits W s t := by
  induction t generalizing s with
  | nil => exact ht
  | cons i t ih =>
    obtain ⟨hi,hv⟩ := ht
    rw [peak,max_le_iff] at hx
    exact ⟨hi,fun hs => d.shape_bound hi hs hY hx.1 hw,ih hv hx.2⟩

lemma fits_tree (b : SquareBlock m) (hm : 0 < m) (hp : Bound b W P)
    (hf : d.Fits W s t) (hr : d.Ready b W P s) :
    d.Ready b W P ∅ := by
  induction t generalizing s with
  | nil => rw [Fits] at hf; rwa [hf] at hr
  | cons i t ih =>
    obtain ⟨hi,hh,hv⟩ := hf
    exact ih hv (d.ready_step b hm hp hi hr hh)

theorem width_attained (hm : 0 < m)
    {q : ℕ} [NeZero q] (hY : 0 < Y)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) (hs : 81*(q:ℝ)*(1+δ) ≤ m*δ)
    (hq : 41472 ≤ (q:ℝ)*δ^2)
    (he : (n:ℝ)*sumSq g/2 ≤ m*Y^2)
    (hw : (1+2*δ)/2*Y ≤ W) : d.possible W := by
  have ht : ∑ i, charge (d.fields Y) i ≤ Fintype.card (Fin m) := by
    rw [d.total_charge Y hm,Fintype.card_fin,div_le_iff₀ (by positivity : 0 < Y^2)]
    exact he
  obtain ⟨t,hb⟩ := best_exists (d.fields Y)
  have hc := peak_bound hd hu (by simpa using hs : 81*(q:ℝ)*(1+δ) ≤
    (Fintype.card (Fin m):ℝ)*δ) hq ht hb
  exact ⟨t,(trials_iff _ _).mpr hb.1,d.fits_peak hY hw hb.1 hc⟩

def depthBits (b : SquareBlock m) (W : ℕ) :=
  ceilQuot ((9*m+4)*W+12*m*b.h) (4*m)

lemma power_bound (b : SquareBlock m) (hm : 0 < m) (W : ℕ) :
    Bound b W (2^depthBits b W) := by
  rw [Bound,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (round_spec (by positivity : 0 < 4*m)).1

lemma depth_mono (b : SquareBlock m) {W V : ℕ} (h : W ≤ V) :
    depthBits b W ≤ depthBits b V := by
  unfold depthBits ceilQuot
  gcongr

lemma allowance_mono (b : SquareBlock m) {W V : ℕ} (h : W ≤ V) :
    allowance b W (2^depthBits b W) ≤ allowance b V (2^depthBits b V) := by
  unfold allowance
  have := depth_mono b h
  gcongr

lemma witness (b : SquareBlock m) (hm : 1 < m) (h : d.possible W) :
    ∃ (t : g.MergeTree univ) (a : ℕ),
      TreeWork t (n-1) a ∧ a ≤ (n-1)*allowance b W (2^depthBits b W) := by
  obtain ⟨t,_,hv⟩ := h
  have hp := power_bound b (by omega) W
  have hr := d.fits_tree b (by omega) hp hv (d.ready_start b hm _ _) (fun _ => false)
  rw [d.root_fibre,card_univ,Fintype.card_fin] at hr
  obtain ⟨u,k,a,hw,hk,ha,_⟩ := hr
  rw [← show k = n-1 by omega]
  exact ⟨_,_,hw,ha⟩

#print axioms width_attained
#print axioms witness
end
end Rectangles.Grid.Cube.Drawing
