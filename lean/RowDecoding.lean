import TransferCount
import FieldImports

/- Exact rational decoding. Only the first r packet samples determine
   the digits. All 2r+1 samples can be checked after decoding. -/
namespace Rectangles.Compact.Decoding
open Finset Polynomial
noncomputable section

def point (j : ℕ) : ℚ := ↑(j+1:ℕ)
def rowPoly (r b x u : ℕ) : ℚ[X] :=
  ∑ i ∈ range r, C (digit (2^b) x (i*r+u) : ℚ)*X^i

def decoder (r : ℕ) (s : ℕ → ℕ) : ℚ[X] :=
  Lagrange.interpolate (range r) point (fun j => (s (j+1) : ℚ))

lemma point_inj : Function.Injective point := by
  intro i j h
  unfold point at h
  have he : i+1 = j+1 := by exact_mod_cast h
  omega

lemma degree_row {r : ℕ} (hr : 0 < r) (b x u : ℕ) :
    (rowPoly r b x u).degree < ↑(range r).card := by
  rw [card_range]
  apply lt_of_le_of_lt degree_le_natDegree
  apply WithBot.coe_lt_coe.mpr
  refine lt_of_le_of_lt (b:=r-1) ?_ (Nat.sub_lt hr (by decide))
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];have := mem_range.mp hi;omega)

lemma eval_row (r b x u j : ℕ) :
    eval (point j) (rowPoly r b x u) = (packet r b x u (j+1) : ℚ) := by
  simp [rowPoly,point,eval_finsetSum,packet]

lemma decode_poly {r : ℕ} (hr : 0 < r) (b x u : ℕ) :
    decoder r (packet r b x u) = rowPoly r b x u :=
  (Lagrange.eq_interpolate_of_eval_eq (fun j => (packet r b x u (j+1):ℚ))
    point_inj.injOn (degree_row hr b x u) (fun j _ => eval_row r b x u j)).symm

theorem decode_digit {i r : ℕ} (hi : i < r) (b x u : ℕ) :
    (decoder r (packet r b x u)).coeff i = ↑(digit (2^b) x (i*r+u)) := by
  rw [decode_poly (by omega),rowPoly,finsetSum_coeff]
  simp [hi]

theorem first_samples {r b x y u : ℕ} (h : ∀ j < r, packet r b x u (j+1) = packet r b y u (j+1))
    (i : ℕ) (hi : i < r) : digit (2^b) x (i*r+u) = digit (2^b) y (i*r+u) := by
  have hd : decoder r (packet r b x u) = decoder r (packet r b y u) :=
    by
      unfold decoder
      apply Lagrange.interpolate_eq_of_values_eq_on
      intro j hj
      rw [h j (mem_range.mp hj)]
  have he := congrArg (fun p : ℚ[X] => p.coeff i) hd
  rw [decode_digit hi,decode_digit hi] at he
  exact_mod_cast he

theorem packets_injective {r b x y : ℕ}
    (hx : x < 2^(r*(r*b))) (hy : y < 2^(r*(r*b)))
    (h : ∀ u < r, ∀ j < r, packet r b x u (j+1) = packet r b y u (j+1)) :
    x = y := by
  have hh (k : ℕ) (hk : k ∈ range (r*r)) : digit (2^b) x k = digit (2^b) y k := by
    have hlt := mem_range.mp hk
    have hr : 0 < r := by by_contra! hr; rw [show r=0 by omega] at hlt; simp at hlt
    have he := first_samples (h (k%r) (Nat.mod_lt k hr)) (k/r)
      ((Nat.div_lt_iff_lt_mul hr).mpr hlt)
    rwa [Nat.mul_comm (k/r),Nat.div_add_mod] at he
  have he := sum_congr (s₁:=range (r*r)) (s₂:=range (r*r))
    (f:=fun k => digit (2^b) x k * (2^b)^k) (g:=fun k => digit (2^b) y k * (2^b)^k)
    rfl (fun k hk => by rw [hh k hk])
  rw [assemble,assemble,digit_span,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at he
  exact he

#print axioms decode_digit
#print axioms packets_injective
end
end Rectangles.Compact.Decoding
