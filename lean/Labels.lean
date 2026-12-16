import Infinity
import Mathlib.Combinatorics.Enumerative.Partition.Basic

/- A partition is the same thing as its bag of part multiplicities
   whenever the weight fits into the available set of part sizes. -/
namespace Rectangles.Grid
open Finset
noncomputable section

variable {N h : ℕ}

def toParts (b : Bag (Fin N)) : Multiset ℕ :=
  ∑ i, Multiset.replicate (b i) (size i)

lemma toParts_sum (b : Bag (Fin N)) : (toParts b).sum = mass size b := by
  change Multiset.sumAddMonoidHom (toParts b) = _
  rw [toParts,map_sum,mass]
  apply sum_congr rfl
  intro i _
  simp [mul_comm]

lemma toParts_count (b : Bag (Fin N)) (i : Fin N) : (toParts b).count (size i) = b i := by
  rw [toParts,Multiset.count_sum']
  simp [Multiset.count_replicate,size,Fin.val_inj]

lemma toParts_bounds (b : Bag (Fin N)) {j : ℕ} (hj : j ∈ toParts b) : 0 < j ∧ j ≤ N := by
  by_contra ht
  have hh : (toParts b).count j = 0 := by
    rw [toParts,Multiset.count_sum']
    apply sum_eq_zero
    intro i _
    have hi : size i ≠ j := by unfold size; omega
    rw [Multiset.count_replicate,ite_eq_right hi]
  exact (Multiset.count_pos.mpr hj).ne' hh

def toBag (N : ℕ) (p : Nat.Partition h) : Bag (Fin N) := fun i => p.parts.count (size i)

lemma toBag_parts (p : Nat.Partition h) (hh : h ≤ N) : toParts (toBag N p) = p.parts := by
  ext j
  by_cases hj : 0 < j ∧ j ≤ N
  · let i : Fin N := ⟨j-1,by omega⟩
    rw [show j = size i by simp only [size,i];omega,toParts_count]
    rfl
  · have hb : j ∉ toParts (toBag N p) := fun H => hj (toParts_bounds _ H)
    have hp : j ∉ p.parts := fun H => hj ⟨p.parts_pos H,(Nat.Partition.le_of_mem_parts H).trans hh⟩
    simp [hb,hp]

lemma toBag_mass (p : Nat.Partition h) (hh : h ≤ N) : mass size (toBag N p) = h := by
  rw [← toParts_sum,toBag_parts p hh,p.parts_sum]

theorem bag_injective (hh : h ≤ N) : Function.Injective (fun p : Nat.Partition h => toBag N p) := by
  intro p q hp
  apply Nat.Partition.ext
  rw [← toBag_parts p hh,← toBag_parts q hh,show toBag N p = toBag N q from hp]

def toOps (p : Nat.Partition h) : List ℕ := p.parts.toList.map Nat.pred

theorem ops_parts (p : Nat.Partition h) : ↑((toOps p).map energy) = p.parts := by
  have he : (toOps p).map energy = p.parts.toList := by
    rw [toOps,List.map_map]
    refine List.map_congr_left (g := id) ?_ |>.trans (List.map_id _)
    intro n hn
    have := p.parts_pos (Multiset.mem_toList.mp hn)
    exact Nat.succ_pred_eq_of_pos this
  rw [he,Multiset.coe_toList]

theorem ops_height (p : Nat.Partition h) : height energy (toOps p) = h := by
  rw [height,← Multiset.sum_coe,ops_parts,p.parts_sum]

theorem ops_perm (p q : Nat.Partition h) : (toOps p).Perm (toOps q) ↔ p=q := by
  constructor
  · intro hp
    apply Nat.Partition.ext
    rw [← ops_parts p,← ops_parts q]
    exact Multiset.coe_eq_coe.mpr (hp.map energy)
  · rintro rfl; exact List.Perm.refl _

#print axioms ops_perm
#print axioms bag_injective
end
end Rectangles.Grid
