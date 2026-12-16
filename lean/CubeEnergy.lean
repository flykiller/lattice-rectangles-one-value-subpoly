import CubeEdges

/- A bundle of c parallel bits contributes c^2. The summation below
   runs over the bits, each weighted with its bundle size. -/
namespace Rectangles.Grid.Cube.Drawing
open Finset
open scoped Classical
noncomputable section

variable {n m : ℕ} {g : BitGraph n} (d : Drawing g m)

def parallel (g : BitGraph n) (e a : g.E) : Prop :=
  (g.src e = g.src a ∧ g.dst e = g.dst a) ∨ (g.src e = g.dst a ∧ g.dst e = g.src a)

def length (g : BitGraph n) (e : g.E) : ℕ := Fintype.card {a // parallel g e a}

def sumSq (g : BitGraph n) : ℕ := ∑ e, length g e

include d

theorem point_count : Fintype.card (Point m) = n := by
  rw [← Fintype.card_congr d.pos,Fintype.card_fin]

theorem vertex_count : n = 2^m := by
  rw [← d.point_count]
  simp [Point]

lemma disjoint_ends (e : g.E) : g.src e ≠ g.dst e := by
  intro h
  apply (d.diff e (d.axis e)).mpr rfl
  rw [h]

lemma partner (e : g.E) : flipBit (d.axis e) (d.pos (g.src e)) = d.pos (g.dst e) := by
  funext i
  by_cases h : i = d.axis e
  · have hn := (d.diff e i).mpr h
    simp only [flipBit,Equiv.coe_fn_mk,ite_eq_left h]
    cases hs : d.pos (g.src e) i <;> cases ht : d.pos (g.dst e) i <;> simp [hs,ht] at hn ⊢
  · have he := not_ne_iff.mp (mt (d.diff e i).mp h)
    simp [flipBit,h,he]

lemma back (e : g.E) : flipBit (d.axis e) (d.pos (g.dst e)) = d.pos (g.src e) := by
  rw [← d.partner e]
  funext i
  by_cases h : i = d.axis e <;> simp [flipBit,h]

lemma same_axis {e a : g.E} (h : parallel g e a) : d.axis a = d.axis e := by
  apply (d.diff e _).mp
  have hn := (d.diff a _).mpr (Eq.refl (d.axis a))
  rcases h with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [hl,hr]; exact hn
  · rw [hl,hr]; exact hn.symm

lemma twins {e a : g.E} (h : d.axis a = d.axis e) (v : Fin n)
    (hv : v = g.src e ∨ v = g.dst e) :
    (v = g.src a ∨ v = g.dst a) ↔ parallel g e a := by
  have hf : g.src e = g.src a → g.dst e = g.dst a := by
    intro ht
    apply d.pos.injective
    rw [← d.partner e,← d.partner a,ht,h]
  have hb : g.src e = g.dst a → g.dst e = g.src a := by
    intro ht
    apply d.pos.injective
    rw [← d.partner e,← d.back a,ht,h]
  have hh : g.dst e = g.src a → g.src e = g.dst a := by
    intro ht
    apply d.pos.injective
    rw [← d.back e,← d.partner a,ht,h]
  have hk : g.dst e = g.dst a → g.src e = g.src a := by
    intro ht
    apply d.pos.injective
    rw [← d.back e,← d.back a,ht,h]
  unfold parallel
  rcases hv with rfl | rfl <;> tauto

lemma local_count (e : g.E) (v : Fin n) (hv : v = g.src e ∨ v = g.dst e) :
    d.mass (d.axis e,d.pos v) = (n:ℝ) * (length g e:ℝ) / 2 := by
  unfold mass length
  rw [d.point_count,Fintype.card_subtype,card_filter,Nat.cast_sum,mul_div_assoc,divide_sum]
  apply congrArg ((n:ℝ) * ·)
  apply sum_congr rfl
  intro a _
  by_cases h : d.axis a = d.axis e
  · have ht := d.twins h v hv
    have hu := d.disjoint_ends a
    by_cases h₁ : v = g.src a
    · simp [hit,h,ht.mp (Or.inl h₁),d.pos.injective.eq_iff,h₁,hu]
    · by_cases h₂ : v = g.dst a
      · simp [hit,h,ht.mp (Or.inr h₂),d.pos.injective.eq_iff,h₂,hu.symm]
      · simp [hit,h,mt ht.mpr (not_or.mpr ⟨h₁,h₂⟩),d.pos.injective.eq_iff,h₁,h₂]
  · simp [h,mt d.same_axis h]

theorem energy :
    mean (fun z => d.mass z ^ 2) = (n:ℝ) * (sumSq g:ℝ) / 2 / m := by
  have he (i : Fin m) : mean (fun y => d.mass (i,y)^2) =
      ∑ e, if d.axis e = i then (n:ℝ) * (length g e:ℝ) / 2 else 0 := by
    simp_rw [sq]
    rw [d.test]
    apply sum_congr rfl
    intro e _
    by_cases h : d.axis e = i
    · subst i
      rw [ite_eq_left rfl,ite_eq_left rfl,d.local_count e _ (Or.inl rfl),
        d.local_count e _ (Or.inr rfl)]
      ring
    · simp [h]
  rw [mean_prod]
  simp_rw [he]
  rw [mean,Fintype.card_fin,sum_comm]
  simp only [Fintype.sum_ite_eq,← divide_sum,← mul_sum,sumSq,Nat.cast_sum]

#print axioms energy
end
end Rectangles.Grid.Cube.Drawing
