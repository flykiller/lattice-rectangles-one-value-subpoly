import BinaryProducts

namespace Rectangles.Grid.Cube.Drawing
open Finset Fast Binary AxisDP
open scoped Classical
noncomputable section

variable {n m : ℕ} {g : BitGraph n} (d : Drawing g m)
variable {s : Finset (Fin m)} {i : Fin m} {W P : ℕ}

def Ready (b : SquareBlock m) (W P : ℕ) (s : Finset (Fin m)) : Prop :=
  ∀ x, ∃ (t : g.MergeTree (d.fibre s x)) (k a : ℕ),
    TreeWork t k a ∧ k+1 = (d.fibre s x).card ∧
    a ≤ k*allowance b W P ∧ (s.card=1 → boundary g (d.fibre s x) ≤ 2*W)

lemma ready_start (b : SquareBlock m) (hm : 1 < m) (W P : ℕ) : d.Ready b W P univ := by
  intro x
  rw [d.all_fibre]
  exact ⟨_,_,_,TreeWork.leaf _,by simp,by simp,by simp [hm.ne']⟩

lemma ready_step (b : SquareBlock m) (hm : 0 < m) (hp : Bound b W P) (hi : i ∈ s)
    (hr : d.Ready b W P s)
    (hs : 1 < s.card → ∀ x, Shape g (d.arm s i x false) (d.arm s i x true) W) :
    d.Ready b W P (s.erase i) := by
  intro x
  let A := d.arm s i x false
  let B := d.arm s i x true
  obtain ⟨ht,hu⟩ := d.split_fibre hi x
  have side (z : Bool) : ∃ (t : g.MergeTree (d.arm s i x z)) (k a : ℕ),
      TreeWork t k a ∧ k+1 = (d.arm s i x z).card ∧
      a ≤ k*allowance b W P ∧ (s.card=1 → boundary g (d.arm s i x z) ≤ 2*W) :=
    hr (Function.update x i z)
  obtain ⟨t₁,k₁,a₁,hw₁,hk₁,ha₁,hy₁⟩ := side false
  obtain ⟨t₂,k₂,a₂,hw₂,hk₂,ha₂,_⟩ := side true
  have op : ∃ (c : g.ProductCircuit A B) (p a : ℕ), Counts c p a ∧ a ≤ allowance b W P := by
    by_cases hj : 1 < s.card
    · exact square_merge b hm hp (hs hj x)
    · have hpos := Finset.card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
      have h₁ : s.card = 1 := by omega
      have h₀ : s.erase i = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hi,h₁])
      have hh : A ∪ B = univ := hu.trans (by rw [h₀,d.root_fibre])
      obtain ⟨p,a,hc,ha⟩ := dot_merge b hm hp ht hh (hy₁ h₁)
      exact ⟨_,p,a,hc,ha⟩
  obtain ⟨c,p,a,hc,ha⟩ := op
  rw [← hu]
  refine ⟨_,_,_,TreeWork.join ht hc hw₁ hw₂,?_,?_,?_⟩
  · rw [card_union_of_disjoint ht,← hk₁,← hk₂]
    omega
  · rw [Nat.add_mul,Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add ha₁ ha₂) ha
  · intro hj
    rw [card_erase_of_mem hi] at hj
    have hh := hs (by omega) x
    exact (boundary_join g A B ht).trans (by rw [two_mul]; exact Nat.add_le_add hh.2.1 hh.2.2)

lemma execute (b : SquareBlock m) (hm : 0 < m) (hp : Bound b W P)
    {Y L : ℝ} (hY : 0 < Y) (hw : L*Y ≤ W) {t : List (Fin m)}
    (ht : Valid s t) (hx : peak (cost (d.fields Y)) s t ≤ L) (hr : d.Ready b W P s) :
    d.Ready b W P ∅ := by
  induction t generalizing s with
  | nil => rw [Valid] at ht; rwa [ht] at hr
  | cons i t ih =>
    obtain ⟨hi,hv⟩ := ht
    rw [peak,max_le_iff] at hx
    exact ih hv hx.2 (d.ready_step b hm hp hi hr fun hs => d.shape_bound hi hs hY hx.1 hw)

include d in
theorem contract_cube (b : SquareBlock m) (hm : 1 < m) (hp : Bound b W P)
    {Y δ : ℝ} {q : ℕ} [NeZero q] (hY : 0 < Y)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) (hs : 81*(q:ℝ)*(1+δ) ≤ m*δ)
    (hq : 41472 ≤ (q:ℝ)*δ^2)
    (he : (n:ℝ)*sumSq g/2 ≤ m*Y^2)
    (hw : (1+2*δ)/2*Y ≤ W) :
    ∃ (t : g.MergeTree univ) (a : ℕ),
      t.solve = g.value ∧ TreeWork t (n-1) a ∧ a ≤ (n-1)*allowance b W P := by
  have hm' : 0 < m := by omega
  have htotal : ∑ i, charge (d.fields Y) i ≤ Fintype.card (Fin m) := by
    rw [d.total_charge Y hm',Fintype.card_fin,div_le_iff₀ (by positivity : 0 < Y^2)]
    exact he
  obtain ⟨t,ht⟩ := best_exists (d.fields Y)
  have hc := peak_bound hd hu (by simpa using hs : 81*(q:ℝ)*(1+δ) ≤
    (Fintype.card (Fin m):ℝ)*δ) hq htotal ht
  have hr := d.execute b hm' hp hY hw ht.1 hc (d.ready_start b hm W P) (fun _ => false)
  rw [d.root_fibre,card_univ,Fintype.card_fin] at hr
  obtain ⟨p,k,a,hw',hk,ha,_⟩ := hr
  rw [← show k = n-1 by omega]
  exact ⟨p,a,p.solve_exact,hw',ha⟩

#print axioms ready_step
#print axioms execute
#print axioms contract_cube
end
end Rectangles.Grid.Cube.Drawing
