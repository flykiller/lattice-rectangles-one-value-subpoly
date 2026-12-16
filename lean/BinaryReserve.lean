import FiberLines

/- A deterministic version of the averaging lemma. A line in a 9 by
   9q array specifies the last nine axes. Two distinct lines meet in
   at most one axis. No concentration theorem is used. -/
namespace Rectangles.Grid.Binary
open Finset Cube Fibers
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Fields (I : Type) := I → (I → Bool) → ℝ
def charge (f : Fields I) (i : I) := mean (fun z => f i z ^ 2)
lemma charge_nonneg (f : Fields I) (i : I) : 0 ≤ charge f i :=
  mean_nonneg (fun _ => sq_nonneg _)

lemma cheap {f : Fields I} {δ : ℝ}
    (ht : ∑ i, charge f i ≤ Fintype.card I) :
    (Fintype.card I : ℝ) * δ ≤
      ((univ.filter fun i => charge f i ≤ 1+δ).card : ℝ) * (1+δ) := by
  let p := fun i => charge f i ≤ 1+δ
  let bad := univ.filter (fun i => ¬ p i)
  have hc : ((univ.filter p).card:ℝ) + (bad.card:ℝ) = Fintype.card I := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=univ) p).trans card_univ
  have hb : (bad.card:ℝ) * (1+δ) ≤ Fintype.card I := by
    calc
      _ = ∑ _ ∈ bad, (1+δ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, charge f i :=
        sum_le_sum fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le
      _ ≤ _ := (sum_le_univ_sum_of_nonneg (charge_nonneg f)).trans ht
  change _ ≤ ((univ.filter p).card:ℝ) * (1+δ)
  linarith only [hb,congrArg (fun x : ℝ => x * (1+δ)) hc]

lemma line_bound {q : ℕ} [NeZero q] (a : Cells 9 q ↪ I)
    (f : Fields I) (ha : ∀ i, charge f (a i) ≤ 2) :
    ∃ c : Lines q, ∀ (u : Fin 9) (z : I → Bool),
      (q:ℝ) * (given (f (a (cell c u))) ((other c u).map a) z -
        mean (f (a (cell c u))))^2 ≤ 41472 := by
  obtain ⟨c,hc⟩ := choice (fun i => f (a i))
    (fun c : Lines q => fun i : Fin 9 => cell c i)
    (fun c i => (other c i).map a) (r:=8)
    (fun c i => by rw [card_map,other_size])
    (fun c d i j h he => (disjoint_map a).mpr (other_disjoint h he))
  refine ⟨c,fun i z => ?_⟩
  have h := (hc i z).trans (sum_le_sum (g:=fun _ => 2) fun j _ => ha j)
  simp only [sum_const,card_univ,nsmul_eq_mul,Cells,Lines,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul] at h
  norm_num [mass] at h
  have hp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [← mul_le_mul_iff_right₀ hp]
  linarith only [h]

def Reserved (f : Fields I) (δ : ℝ) (H : Finset I) : Prop :=
  H.card = 9 ∧ ∀ i ∈ H, charge f i ≤ 1+δ ∧
    ∀ z, given (f i) (H.erase i) z ≤ 1+2*δ

theorem reserve {q : ℕ} [NeZero q] {f : Fields I} {δ : ℝ}
    (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hs : 81*(q:ℝ)*(1+δ) ≤ (Fintype.card I:ℝ)*δ)
    (hq : 41472 ≤ (q:ℝ)*δ^2)
    (ht : ∑ i, charge f i ≤ Fintype.card I) :
    ∃ H, Reserved f δ H := by
  let pool := univ.filter (fun i => charge f i ≤ 1+δ)
  have hp : Fintype.card (Cells 9 q) ≤ Fintype.card ↥pool := by
    rw [Fintype.card_coe]
    have hn : (0:ℝ) < 1+δ := by linarith
    have hc : 81*(q:ℝ) ≤ pool.card :=
      (mul_le_mul_iff_left₀ hn).mp (hs.trans (cheap ht))
    simp only [Cells,Fintype.card_prod,Fintype.card_fin]
    rw [← Nat.mul_assoc]
    exact_mod_cast hc
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hp
  let a := g.trans (Function.Embedding.subtype (fun i => i ∈ pool))
  have ha (j) : charge f (a j) ≤ 1+δ := (mem_filter.mp (g j).property).2
  obtain ⟨c,hc⟩ := line_bound a f (fun j => (ha j).trans (by linarith))
  let p : Fin 9 ↪ Cells 9 q := ⟨cell c,cell_inj c⟩
  let h := p.trans a
  refine ⟨univ.map h,by simp,?_⟩
  intro i hi
  obtain ⟨u,_,rfl⟩ := mem_map.mp hi
  refine ⟨ha (cell c u),fun z => ?_⟩
  have he : (univ.map h).erase (h u) = (other c u).map a := by
    rw [← map_erase]
    unfold h
    rw [← map_map,map_eq_image p]
    rfl
  rw [he]
  have hq' : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hm : mean (f (h u)) ^ 2 ≤ 1+δ :=
    (square_mean (f (h u))).trans (ha (cell c u))
  have hv : (given (f (h u)) ((other c u).map a) z - mean (f (h u)))^2 ≤ δ^2 :=
    (mul_le_mul_iff_right₀ hq').mp ((hc u z).trans hq)
  have hj : mean (f (h u)) ≤ 1+δ := by nlinarith
  have hk : given (f (h u)) ((other c u).map a) z - mean (f (h u)) ≤ δ := by nlinarith
  linarith only [hj,hk]

#print axioms cheap
#print axioms line_bound
#print axioms reserve
end
end Rectangles.Grid.Binary
