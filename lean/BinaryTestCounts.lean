import BinaryProbes

/- Basis assignments visited in the two finite tests after the length
   check. Coefficient arithmetic per assignment is polynomial. -/
namespace Rectangles.Grid.Binary.Tasks
open Finset CubeCode
open scoped Classical
noncomputable section

variable {N t m h : ℕ}

def endpoint (d : Wiring N) (x : d.Row) : d.E → Bool × Bool :=
  fun i => (x (d.src i) ⟨i,Or.inl rfl⟩,x (d.dst i) ⟨i,Or.inr rfl⟩)

lemma all_ends (d : Wiring N) :
    Fintype.card d.Row ≤ 2^(2*Fintype.card d.E) := by
  have he : Function.Injective (endpoint d) := by
    intro x y he
    funext j i
    obtain ⟨i,hi⟩ := i
    rcases hi with rfl|rfl
    · exact congrArg Prod.fst (congrFun he i)
    · exact congrArg Prod.snd (congrFun he i)
  apply (Fintype.card_le_of_injective (endpoint d) he).trans
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,pow_mul,sq]

lemma n_pairs (hn : N ≤ t) : Fintype.card (Pair N) ≤ t^2 := by
  have := count_pairs N
  have := Nat.pow_le_pow_left hn 2
  omega

lemma demand_count (z : Profile (2^m)) (hm : 2^m ≤ t) (hh : h ≤ t) :
    Fintype.card (lines (slotsFor h z)).E ≤ t^5 := by
  change Fintype.card (Σ e, Fin (slotsFor h z e)) ≤ _
  rw [Fintype.card_sigma]
  have hb (i : Pair (2^m)) : Fintype.card (Fin (slotsFor h z i)) ≤ t * t^2 := by
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul hh ((Nat.le_of_lt_succ (z.val i).isLt).trans
      (Nat.pow_le_pow_left hm 2))
  apply (sum_le_sum (s:=univ) (fun i _ => hb i)).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (n_pairs hm)).trans_eq (by ring)

lemma supply_count (w : Lengths m) (hm : 2^m ≤ t) (hw : ∀ i, w i ≤ t) :
    Fintype.card (CubeCode.cube w).E ≤ t^3 := by
  change Fintype.card (Σ e, Fin (w e)) ≤ _
  rw [Fintype.card_sigma]
  have hl : Fintype.card (Link m) ≤ t^2 :=
    (Fintype.card_subtype_le _).trans (n_pairs hm)
  apply (sum_le_sum (s:=univ) (fun i _ => (Fintype.card_fin _).trans_le (hw i))).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hl).trans_eq (by ring)

theorem transfer_tests (z : Profile (2^m)) (w : Lengths m)
    (hm : 2^m ≤ t) (hh : h ≤ t) (hw : ∀ i, w i ≤ t) :
    Fintype.card (lines (slotsFor h z)).Row * Fintype.card ((CubeCode.cube w).E → Bool) ≤
      tests t := by
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hm
  have hs := (supply_count w hm hw).trans (Nat.pow_le_pow_right ht (show 3 ≤ 5 by decide))
  have hd := demand_count z hm hh
  apply (Nat.mul_le_mul_right _ (all_ends _)).trans
  rw [Fintype.card_fun,Fintype.card_bool,← pow_add,tests]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem square_tests (hh : h ≤ t) :
    (Fintype.card (Fin (2^h)))^6 ≤ tests t := by
  rw [Fintype.card_fin,← pow_mul,tests]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms all_ends
#print axioms transfer_tests
#print axioms square_tests
end
end Rectangles.Grid.Binary.Tasks
