import BinaryLeaves

namespace Rectangles.Grid.Binary
open Finset Cube
open scoped Classical
noncomputable section

variable {n : ℕ} (g : BitGraph n)

def volume (V : Finset (Fin n)) := ∑ i ∈ V, ∑ j, wire g i j
def pins (i : Fin n) := Fintype.card (g.wires.Pin i)

lemma incidence (hg : Loopless g) (i : Fin n) : pins g i = ∑ j, wire g i j := by
  have hw (j : Fin n) : wire g i j = g.width i j := by
    by_cases h : i=j
    · subst j
      rw [wire,ite_eq_left rfl,width_sum]
      symm
      apply sum_eq_zero
      intro e _
      have hn := hg e
      simp only [joins]
      grind
    · exact ite_eq_right h
  simp_rw [hw,width_sum]
  rw [pins,Fintype.card_subtype,card_filter,sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [Wiring.here,BitGraph.wires]
  by_cases hi : i=g.src e
  · subst i
    simp [joins,(hg e).symm]
  by_cases hj : i=g.dst e
  · subst i
    simp [joins,hg e]
  simp [joins,hi,hj,Ne.symm hi,Ne.symm hj]

lemma volume_sum (hg : Loopless g) (V : Finset (Fin n)) :
    volume g V = ∑ i ∈ V, pins g i := by simp_rw [incidence g hg]; rfl

lemma pins_volume (hg : Loopless g) (i : Fin n) :
    pins g i = volume g {i} := by rw [volume_sum g hg,sum_singleton]

lemma volume_power (V : Finset (Fin n)) :
    volume g V ^ 2 ≤ V.card * n * (2*g.energy) := by
  let f (z : Fin n × Fin n) := wire g z.1 z.2
  have he := sum_mul_sq_le_sq_mul_sq (V ×ˢ (univ : Finset (Fin n))) (fun _ => (1:ℕ)) f
  simp only [one_mul,one_pow,sum_const,card_product,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one,sum_product] at he
  apply he.trans
  rw [← twice_energy]
  exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))

lemma wire_pin (hg : Loopless g) (i j : Fin n) : wire g i j ≤ pins g i := by
  rw [incidence g hg]
  exact single_le_sum (f:=wire g i) (fun _ _ => Nat.zero_le _) (mem_univ j)

lemma width_pin (hg : Loopless g) (i j : Fin n) : g.width i j ≤ pins g i := by
  by_cases h : i=j
  · subst i
    have hh : g.width j j = 0 := by
      rw [width_sum]
      apply sum_eq_zero
      intro e _
      have hn := hg e
      simp only [joins]
      grind
    rw [hh]
    exact Nat.zero_le _
  simpa only [wire,ite_eq_right h] using wire_pin g hg i j

variable {m : ℕ} (d : Drawing g m)

include d in
lemma limited_neighbours (i : Fin n) :
    (univ.filter fun j => 0 < wire g i j).card ≤ m := by
  let next (a : Fin m) := d.pos.symm (flipBit a (d.pos i))
  have hs : (univ.filter fun j => 0 < wire g i j) ⊆ univ.image next := by
    intro j hj
    have hh := (mem_filter.mp hj).2
    rw [wire] at hh
    split at hh
    · omega
    obtain ⟨e,he⟩ := card_pos.mp hh
    refine mem_image.mpr ⟨d.axis e,mem_univ _,?_⟩
    unfold next
    rw [Equiv.symm_apply_eq]
    rcases (mem_filter.mp he).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact d.partner e
    · have hp : (flipBit (d.axis e)) (flipBit (d.axis e) (d.pos (g.src e))) = d.pos (g.src e) :=
        by funext a; simp [flipBit]; split <;> simp
      rwa [d.partner e] at hp
  exact ((card_le_card hs).trans card_image_le).trans_eq (by simp)

include d in
theorem cube_pin (i : Fin n) :
    pins g i ^ 2 ≤ m * (2*Drawing.sumSq g) := by
  let z := univ.filter (fun j => 0 < wire g i j)
  have he : pins g i = ∑ j ∈ z, wire g i j := by
    rw [incidence g d.disjoint_ends]
    symm
    apply sum_subset (subset_univ _)
    intro j hj hn
    exact Nat.eq_zero_of_not_pos fun h => hn (mem_filter.mpr ⟨hj,h⟩)
  have hh := sum_mul_sq_le_sq_mul_sq z (fun _ => (1:ℕ)) (wire g i)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at hh
  rw [he,sumSq_eq _ d.disjoint_ends,← twice_energy]
  apply hh.trans
  apply Nat.mul_le_mul (limited_neighbours g d i)
  apply le_trans (sum_le_sum_of_subset (subset_univ z))
  exact single_le_sum (f:=fun a => ∑ j, wire g a j ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ i)

#print axioms volume_power
#print axioms cube_pin
end
end Rectangles.Grid.Binary
