import FastTurn
import FastStair

namespace Rectangles.Fast

def moments (n m : ℕ) (a b : ℤ) : Six :=
  if _hm : 0 < m then
    let u := a%m
    let v := b%m
    let h := height n m u v
    let z := if h = 0 then zero else moments h u.toNat m (m-v+u-1)
    addLine n (a/m) (b/m) (turn n h z)
  else zero
termination_by m
decreasing_by exact rem_lt _hm a

theorem moments_ok (n m : ℕ) (a b : ℤ) (hm : 0 < m) :
    moments n m a b = totals n (stair m a b) := by
  induction m using Nat.strong_induction_on generalizing n a b with
  | ind m ih =>
    let u := a%m
    let v := b%m
    let h := height n m u v
    have hu : 0 ≤ u := Int.emod_nonneg _ (by omega)
    have hv : 0 ≤ v := Int.emod_nonneg _ (by omega)
    have hv' : v < m := Int.emod_lt_of_pos _ (by omega)
    have child :
        (if h = 0 then zero else moments h u.toNat m (m-v+u-1)) =
          totals h (inverse m u v) := by
      split
      · next h0 => rw [h0,totals_empty]
      · next h0 =>
        have := height_slope hv hv' hu h0
        exact ih u.toNat (rem_lt hm a) _ _ _ (by omega)
    rw [moments,dite_eq_left hm]
    change addLine n (a/m) (b/m)
      (turn n h (if h = 0 then zero else moments h u.toNat m (m-v+u-1))) = _
    rw [child,(stair_tiles n hm hu hv hv').turn_ok,addLine_ok]
    exact totals_same fun i _ => (reduce_line hm a b i).symm

#print axioms moments_ok
end Rectangles.Fast
