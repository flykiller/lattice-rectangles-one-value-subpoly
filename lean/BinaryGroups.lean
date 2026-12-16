import BinaryIncidence

namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

def cluster {n k : ℕ} (f : Fin n → Fin k) (i : Fin k) := univ.filter (fun x => f x=i)

lemma row_card {n R S : ℕ} (u : Position n R S) (i : Fin R) :
    (cluster u.rows i).card = S := by
  let f : Fin S ↪ Fin n := ⟨fun y => u.cell.symm (i,y),
    fun _ _ h => (Prod.mk.inj (u.cell.symm.injective h)).2⟩
  have he : cluster u.rows i = univ.map f := by
    apply Finset.ext
    intro x
    rw [cluster,Finset.mem_filter,Finset.mem_map]
    simp only [Finset.mem_univ,true_and,Position.rows]
    change (u.cell x).1=i ↔ ∃ y, u.cell.symm (i,y) = x
    simp only [Equiv.symm_apply_eq]
    exact ⟨fun h => ⟨(u.cell x).2,Prod.ext h.symm rfl⟩,
      by rintro ⟨y,h⟩; rw [← h]⟩
  rw [he,card_map,card_univ,Fintype.card_fin]

lemma col_card {n R S : ℕ} (u : Position n R S) (j : Fin S) :
    (cluster u.cols j).card = R := by
  let f : Fin R ↪ Fin n := ⟨fun x => u.cell.symm (x,j),
    fun _ _ h => (Prod.mk.inj (u.cell.symm.injective h)).1⟩
  have he : cluster u.cols j = univ.map f := by
    apply Finset.ext
    intro x
    rw [cluster,Finset.mem_filter,Finset.mem_map]
    simp only [Finset.mem_univ,true_and,Position.cols]
    change (u.cell x).2=j ↔ ∃ y, u.cell.symm (y,j) = x
    simp only [Equiv.symm_apply_eq]
    exact ⟨fun h => ⟨(u.cell x).1,Prod.ext rfl h.symm⟩,
      by rintro ⟨y,h⟩; rw [← h]⟩
  rw [he,card_map,card_univ,Fintype.card_fin]

lemma layer_size {K j : ℕ} (hk : 2 ≤ K) (hj : 0 < j) : j*K ≤ K^j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ ((show i+1 ≤ 2^i from Nat.lt_two_pow_self).trans
    (Nat.pow_le_pow_left hk _))

lemma row_group {K j : ℕ} (hk : 2 ≤ K) (hj : 1 < j)
    (u : Position (K^j) (K^(j/2)) (K^(j-j/2))) (i : Fin (K^(j/2))) :
    j*K*(cluster u.rows i).card ≤ 3*K^j := by
  rw [row_card]
  have hi := layer_size hk (show 0 < j/2 by omega)
  calc
    _ ≤ 3*K^(j/2)*K^(j-j/2) := Nat.mul_le_mul_right _
      (by linarith only [hi,Nat.mul_le_mul_right K (show j ≤ 3*(j/2) by omega)])
    _ = _ := by rw [mul_assoc,← factor]

lemma col_group {K j : ℕ} (hk : 2 ≤ K) (hj : 1 < j)
    (u : Position (K^j) (K^(j/2)) (K^(j-j/2))) (i : Fin (K^(j-j/2))) :
    j*K*(cluster u.cols i).card ≤ 3*K^j := by
  rw [col_card]
  have hi := layer_size hk (show 0 < j-j/2 by omega)
  calc
    _ ≤ 3*K^(j-j/2)*K^(j/2) := Nat.mul_le_mul_right _
      (by linarith only [hi,Nat.mul_le_mul_right K (show j ≤ 3*(j-j/2) by omega)])
    _ = _ := by rw [mul_assoc,mul_comm (K^(j-j/2)),← factor]

variable {K j : ℕ}
def groups (K j : ℕ) (g : BitGraph (K^j)) :=
  if 1 < j then
    let u := layout g (factor K j)
    max (univ.sup fun i => volume g (cluster u.rows i))
        (univ.sup fun i => volume g (cluster u.cols i))
  else 0
def maxPin {n : ℕ} (g : BitGraph n) := univ.sup (pins g)
def surrounding (K j : ℕ) (g : BitGraph (K^j)) := max (maxPin g) (groups K j g)

lemma surrounding_le {V : ℕ} (g : BitGraph (K^j)) (h : Loopless g)
    (hk : 2 ≤ K) (hj : 0 < j)
    (hu : ∀ s : Finset (Fin (K^j)), j*K*s.card ≤ 3*K^j → volume g s ≤ V) :
    surrounding K j g ≤ V := by
  rw [surrounding,max_le_iff]
  constructor
  · apply Finset.sup_le
    intro i _
    rw [pins_volume _ h]
    apply hu
    rw [card_singleton,mul_one]
    exact (layer_size hk hj).trans (by omega)
  · rw [groups]
    split
    next hj' =>
      dsimp only
      exact max_le (Finset.sup_le fun i _ => hu _ (row_group hk hj' _ i))
        (Finset.sup_le fun i _ => hu _ (col_group hk hj' _ i))
    · exact Nat.zero_le _

#print axioms surrounding_le
end
end Rectangles.Grid.Binary
