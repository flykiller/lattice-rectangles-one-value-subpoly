import Pieces

/- The same scalar piece has two separated formulas. The summation set
   is the exact weight window, not the box used to prove the jet lemma. -/
namespace Rectangles.Grid
open Finset
noncomputable section

variable {N h k r : ℕ}

lemma extract (x : List ℕ) (u v w a : ℚ) (f g : List ℕ → ℚ) :
    w/u * dress x (fun p => f p * a / v * g p) =
    u⁻¹ * dress x (fun p => f p * g p) * (w * (a/v)) := by
  have he : (fun p => f p * a / v * g p) = (fun p => a/v * (f p * g p)) := by
    funext p
    simp only [div_eq_mul_inv]
    ring
  rw [he,dress_mul]
  simp only [div_eq_mul_inv]
  ring

theorem col_cut (x y : List ℕ) (t s : Bag (Fin N))
    (hx : height energy x = h) (hy : height energy y = h)
    (hs : mass size s = k) (hN : 2*(h+k) ≤ N) (hr : r ≤ 2*(h+k)) :
    piece h x y t s r =
    ∑ b ∈ window N (2*h) r, first h x t b r (mass size b) * second h y b s := by
  let f (b : Bag (Fin N)) (p : List ℕ) :=
    flow p t b * flow y b s / fac b * coord (height energy p + h) r (mass size b)
  have he : component x y t s r = dress x (fun p => ∑ b ∈ cube (Fin N) N, f b p) := by
    apply dress_congr
    intro p _
    rw [coeff_zero _ _ _ _ (by omega) (by omega),hy]
  rw [piece,he,← dress_sum x _ f,mul_sum]
  have eq (b : Bag (Fin N)) :
      weight h y / fac t * dress x (f b) = first h x t b r (mass size b) * second h y b s :=
    extract x _ _ _ _ (fun p => flow p t b) (fun p => coord (height energy p+h) r (mass size b))
  simp_rw [eq]
  symm
  apply sum_subset (filter_subset _ _)
  intro b hmem hb
  rw [mem_filter,and_iff_right hmem] at hb
  rw [first_vanish hx _ _ (by omega),zero_mul]

theorem row_cut (x y : List ℕ) (t s : Bag (Fin N))
    (hx : height energy x = h) (hy : height energy y = h)
    (ht : mass size t = k) (hs : mass size s = k)
    (hN : 2*(h+k) ≤ N) (hr : r ≤ 2*(h+k)) :
    piece h x y t s r =
    ∑ b ∈ window N (2*h) (2*(h+k)-r),
      first h x b s (r+mass size b) (2*k) * second h y t b := by
  let f (b : Bag (Fin N)) (p : List ℕ) :=
    flow p b s * flow y t b / fac b * coord (height energy p + h) (r+mass size b) (2*k)
  have he : component x y t s r = dress x (fun p => ∑ b ∈ cube (Fin N) N, f b p) := by
    apply dress_congr
    intro p hp
    rw [coeff_infty _ _ _ _ ht hs (by omega),hy]
  rw [piece,he,← dress_sum x _ f,mul_sum]
  have eq (b : Bag (Fin N)) :
      weight h y / fac t * dress x (f b) =
      first h x b s (r+mass size b) (2*k) * second h y t b := by
    have hh := extract x (fac t) (fac b) (weight h y) (flow y t b)
      (fun p => flow p b s) (fun p => coord (height energy p+h) (r+mass size b) (2*k))
    refine hh.trans ?_
    simp only [first,second,div_eq_mul_inv]
    ring
  simp_rw [eq]
  symm
  apply sum_subset (filter_subset _ _)
  intro b hmem hb
  rw [mem_filter,and_iff_right hmem] at hb
  rw [first_vanish hx _ _ (by omega),zero_mul]

#print axioms col_cut
#print axioms row_cut
end
end Rectangles.Grid
