import BinaryDirect
import BinaryRoot

namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

/-- Duplicate each crossing term and double the direct terms.
    The vector then has exactly S² entries. -/
theorem weighted {S : ℕ} (a : Fin S → ℕ) (b : Pair S → ℕ) :
    2 * ((∑ x, a x) + (∑ y, b y))^2 ≤
      S^2 * (2 * (∑ x, a x ^ 2) + (∑ y, b y ^ 2)) := by
  let I := Fin S ⊕ Pair S ⊕ Pair S
  let z : I → ℕ := Sum.elim (fun x => 2 * a x) (Sum.elim b b)
  have hc : Fintype.card I = S^2 := by
    simp [I,← two_mul,count_pairs]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℕ)) z
  simp only [one_mul,one_pow,sum_const,card_univ,hc,smul_eq_mul,mul_one] at h
  dsimp only [I,z] at h
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_pow,← mul_sum] at h
  linarith only [h]

theorem merged_energy {R S : ℕ} (g : BitGraph R)
    (a : Pair R → Fin S → ℕ) (b : Pair R → Pair S → ℕ)
    (h : ∀ i : Pair R, g.width i.val.1 i.val.2 = (∑ x, a i x) + ∑ j, b i j) :
    2*g.energy ≤ S^2 * (2*quad a + quad b) := by
  rw [energy_pairs]
  simp_rw [h]
  have hc := sum_le_sum (s:=univ) (fun i _ => weighted (a i) (b i))
  rwa [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum] at hc

lemma children {n R S : ℕ} (u : Position n R S) (g : BitGraph n)
    (p : (u.spread g).d.Pages) (hn : n=R*S) :
    2 * (R^2 * ((alongRows u g).merged p).energy +
        S^2 * ((alongCols u g).merged p).energy) ≤
      n^2 * (2 * (quad (directR u g) + quad (directS u g)) +
        (quad (first u g p) + quad (second u g p))) := by
  have hr := merged_energy _ _ _ (row_width u g p)
  have hs := merged_energy _ _ _ (col_width u g p)
  rw [congrArg (·^2) hn]
  linarith only [Nat.mul_le_mul_left (R^2) hr,Nat.mul_le_mul_left (S^2) hs]

#print axioms weighted
#print axioms children
end
end Rectangles.Grid.Binary
