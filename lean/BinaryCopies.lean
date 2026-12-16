import BinaryRounding

namespace Rectangles.Grid.Binary
open Finset
noncomputable section

lemma pad_algebra {K B h E : ℝ} (hk : 1 ≤ K) (hb : B^2 ≤ E) :
    (1+1/K)*E + K^2*((1+K)*(B/K^2+h*K^2)^2)
      ≤ (1+5/K)*E + 4*h^2*K^7 := by
  have hp : 0 < K := by linarith
  have he : 0 ≤ E := (sq_nonneg _).trans hb
  have hh : (B/K^2+h*K^2)^2 ≤ 2*(E/(K^2)^2 + (h*K^2)^2) := by
    have hu : (B/K^2)^2 ≤ E/(K^2)^2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right hb (by positivity)
    nlinarith only [hu,sq_nonneg (B/K^2-h*K^2)]
  calc
    _ ≤ (1+1/K)*E + K^2*((2*K)*(2*(E/(K^2)^2 + (h*K^2)^2))) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith) hh (sq_nonneg _) (by positivity)) (by positivity))
    _ = _ := by field_simp; ring

variable {D S : Type} [Fintype D] [Fintype S]

def norm2 (f : D → ℕ) := ∑ e, (f e:ℝ)^2

lemma norm2_nonneg (f : D → ℕ) : 0 ≤ norm2 f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem pad_norm {K B h : ℕ} (hk : 0 < K) (hB : 0 < B) (hh : 0 < h)
    (b : D → ℕ) (hb : ∀ e, b e ≤ B) (he : ∃ e, b e = B) (hc : Fintype.card D ≤ K^2) :
    norm2 (fun e => padded (K^2) B h (b e)) ≤
      (1+5/(K:ℝ))*norm2 b + 4*(h:ℝ)^2*K^7 := by
  have hp : 0 < (K:ℝ) := by positivity
  have hu : (1:ℝ) ≤ K := by exact_mod_cast hk
  let L := (1+(K:ℝ))*((B:ℝ)/K^2+h*K^2)^2
  have hl : 0 ≤ L := by unfold L; positivity
  have ht : (B:ℝ)^2 ≤ norm2 b := by
    obtain ⟨e,he⟩ := he
    rw [← he]
    exact single_le_sum (f:=fun i => (b i:ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ e)
  calc
    _ ≤ ∑ e, ((1+1/(K:ℝ))*(b e:ℝ)^2 + L) :=
      sum_le_sum fun e _ => young hp (by positivity) (pad_error hB hh hk (hb e))
    _ = (1+1/(K:ℝ))*norm2 b + Fintype.card D * L := by
      rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,norm2]
    _ ≤ (1+1/(K:ℝ))*norm2 b + (K:ℝ)^2 * L :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hl)
    _ ≤ _ := pad_algebra hu ht

lemma norm2_copies {N : ℕ} (c : Fin N → S → ℕ) :
    norm2 (fun e => ∑ j, c j e) ≤ (N:ℝ) * ∑ j, norm2 (c j) := by
  simp only [norm2,Nat.cast_sum]
  conv_rhs => rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e _
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin N => (1:ℝ)) (fun j => (c j e:ℝ))

lemma norm2_scale (N : ℕ) (b : D → ℕ) :
    norm2 (fun e => N*b e) = (N:ℝ)^2*norm2 b := by
  simp only [norm2,Nat.cast_mul,mul_pow,← mul_sum]

theorem copy_norm {N : ℕ} {R : ℝ} (b : D → ℕ) (c : Fin N → S → ℕ)
    (hc : ∀ j, 2*norm2 (c j) ≤ R*norm2 b) :
    2*norm2 (fun e => ∑ j, c j e) ≤ R*norm2 (fun e => N*b e) := by
  have ht := sum_le_sum (s:=univ) (fun j _ => hc j)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  rw [norm2_scale]
  apply (mul_le_mul_of_nonneg_left (norm2_copies c) (by norm_num : (0:ℝ) ≤ 2)).trans
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (N:ℝ))]

/-- Every selection of one summand per independent copy satisfies this
    estimate. The input bound only involves lengths before padding. -/
theorem supply_norm {K B h : ℕ} {δ : ℝ} (hk : 0 < K) (hB : 0 < B) (hh : 0 < h)
    (hd : 0 ≤ δ) (b : D → ℕ) (hb : ∀ e, b e ≤ B)
    (he : ∃ e, b e = B) (hc : Fintype.card D ≤ K^2)
    (c : Fin (copies (K^2) B h) → S → ℕ)
    (hl : ∀ j, 2*norm2 (c j) ≤ (1+δ)*K*norm2 (fun e => h*entry (K^2) B (b e))) :
    2*norm2 (fun e => ∑ j, c j e) ≤ (1+δ)*K*
      ((1+5/(K:ℝ))*norm2 b + 4*(h:ℝ)^2*K^7) := by
  have ht := copy_norm _ c hl
  simp only [← Nat.mul_assoc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (pad_norm hk hB hh b hb he hc) (by positivity))

#print axioms pad_norm
#print axioms copy_norm
#print axioms supply_norm
end
end Rectangles.Grid.Binary
