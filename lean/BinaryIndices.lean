import BinaryFibre

namespace Rectangles.Grid.Cube.Drawing
open Finset Binary Fibers
open scoped Classical
noncomputable section

variable {n m : ℕ} {g : BitGraph n} (d : Drawing g m)

def fields (Y : ℝ) : Fields (Fin m) := fun i z => d.mass (i,z) / Y

theorem total_charge (Y : ℝ) (hm : 0 < m) :
    ∑ i, charge (d.fields Y) i = (n:ℝ) * (sumSq g:ℝ) / 2 / Y^2 := by
  have hh := d.energy
  rw [mean_prod] at hh
  conv_lhs at hh => rw [mean,Fintype.card_fin]
  have hp : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have he := (div_left_inj₀ hp).mp hh
  simp only [charge,fields,div_pow]
  simp only [div_eq_mul_inv,mean_right,← sum_mul]
  rw [he]
  ring

lemma mark_fibre (s : Finset (Fin m)) (x : Point m) (v : Fin n) :
    mark s x (d.pos v) = hit (v ∈ d.fibre s x) := by
  by_cases h : v ∈ d.fibre s x
  · rw [hit,ite_eq_left h]
    exact prod_eq_one fun i hi => ite_eq_left ((d.mem_fibre s x v).mp h i hi)
  · rw [hit,ite_eq_right h]
    rw [mem_fibre] at h
    push Not at h
    obtain ⟨i,hi,hx⟩ := h
    exact prod_eq_zero hi (ite_eq_right hx)

variable {s : Finset (Fin m)} {i : Fin m}
theorem packet_count (Y : ℝ) (hi : i ∈ s) (x : Point m) :
    packet (d.fields Y) s i x =
    (∑ e, if g.border (d.fibre s x) e ∧ d.axis e=i then (1:ℝ) else 0) / Y := by
  simp only [packet,fields,div_eq_mul_inv,mul_right_comm _ Y⁻¹,mean_right]
  rw [d.test]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [d.mark_fibre,d.mark_fibre,d.exposed]
  by_cases he : d.axis e = i
  · have hn := d.endpoints (s.erase i) x e (by simp [he])
    by_cases h : g.src e ∈ d.fibre (s.erase i) x
    · norm_num [he,hi,hit,h,hn.mp h]
    · simp [he,hi,hit,h,mt hn.mpr h]
  · simp [he]

def innerBits (g : BitGraph n) (A B : Finset (Fin n)) :=
  Fintype.card {e // g.common A B e}

def outerBits (g : BitGraph n) (A B : Finset (Fin n)) :=
  Fintype.card {e // g.border A e ∧ ¬ g.common A B e}

theorem shared_count (Y : ℝ) (hi : i ∈ s) (x : Point m) (b : Bool) :
    packet (d.fields Y) s i (Function.update x i b) =
    (innerBits g (d.arm s i x b) (d.arm s i x (!b)) : ℝ)/Y := by
  rw [d.packet_count Y hi,innerBits,Fintype.card_subtype,card_filter,Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [d.common_dir hi]
  change (if g.border (d.arm s i x b) e ∧ d.axis e=i then (1:ℝ) else 0) = _
  split <;> simp

theorem external_count (Y : ℝ) (hi : i ∈ s) (x : Point m) (b : Bool) :
    outside (d.fields Y) s i (Function.update x i b) =
    (outerBits g (d.arm s i x b) (d.arm s i x (!b)) : ℝ)/Y := by
  let A := d.arm s i x b
  have he (j) (hj : j ∈ s.erase i) :
      packet (d.fields Y) s j (Function.update x i b) =
        (∑ e, if g.border A e ∧ d.axis e=j then (1:ℝ) else 0)/Y :=
    d.packet_count Y (mem_erase.mp hj).2 _
  rw [outside,sum_congr rfl he]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm,outerBits,
    Fintype.card_subtype,card_filter,Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [d.common_dir hi]
  by_cases hb : g.border A e
  · have hj : d.axis e ∈ s := ((d.exposed s (Function.update x i b) e).mp hb).1
    unfold A at hb ⊢
    by_cases h : d.axis e = i
    · subst i
      simp [hb]
    · simp [hb,hj,h]
  · simp [A] at hb
    simp [A,hb]

#print axioms total_charge
#print axioms packet_count
#print axioms shared_count
#print axioms external_count
end
end Rectangles.Grid.Cube.Drawing
