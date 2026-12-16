import FastTiles

/- Euclidean division works also for a negative slope. Only the remainder
   after removing the integral line is a nondecreasing staircase. -/
namespace Rectangles.Fast

def stair (m : ℕ) (u v : ℤ) (i : ℕ) : ℤ := (u*i+v)/m

def height (n m : ℕ) (u v : ℤ) : ℕ := (stair m u v (n-1)).toNat

def inverse (m : ℕ) (u v : ℤ) := stair u.toNat m (m-v+u-1)

variable {n m : ℕ} {u v : ℤ}

theorem reduce_line (hm : 0 < m) (a b : ℤ) (i : ℕ) :
    stair m a b i = stair m (a%m) (b%m) i + a/m*i + b/m := by
  have h : a*i+b = a%m*i+b%m + (m:ℤ)*(a/m*i+b/m) := by
    calc
      _ = (a%m + (m:ℤ)*(a/m))*i + (b%m + (m:ℤ)*(b/m)) := by
        rw [Int.emod_add_mul_ediv,Int.emod_add_mul_ediv]
      _ = _ := by ring
  unfold stair
  rw [h,Int.add_mul_ediv_left _ _ (by omega)]
  ring

theorem height_slope (hv : 0 ≤ v) (hv' : v < m) (hu : 0 ≤ u)
    (hh : height n m u v ≠ 0) : 0 < u := by
  by_contra he
  have hu0 : u = 0 := by omega
  simp [height,stair,hu0,Int.ediv_eq_zero_of_lt hv hv'] at hh

theorem stair_inverse (hm : 0 < m) (hu : 0 < u) (v : ℤ) (i j : ℕ) :
    (j:ℤ) < stair m u v i ↔ inverse m u v j ≤ i := by
  unfold inverse stair
  rw [Int.toNat_of_nonneg hu.le,← Int.add_one_le_iff,Int.le_ediv_iff_mul_le (by omega),
    Int.ediv_le_iff_le_mul hu]
  constructor <;> intro H <;> linarith

theorem stair_tiles (n : ℕ) (hm : 0 < m) (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : v < m) :
    Tiles n (height n m u v) (stair m u v) (inverse m u v) where
  row i hi := by
    constructor
    · exact Int.ediv_nonneg (by positivity) (by omega)
    · have he : stair m u v i ≤ stair m u v (n-1) := by
        apply Int.ediv_le_ediv (by omega)
        exact add_le_add (mul_le_mul_of_nonneg_left (by omega) hu) le_rfl
      unfold height
      omega
  col j hj := by
    have hu' := height_slope hv hv' hu (by omega : height n m u v ≠ 0)
    constructor
    · apply Int.ediv_nonneg _ (by omega)
      have := mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg j)
      omega
    · have hlast : (j:ℤ) < stair m u v (n-1) := by unfold height at hj; omega
      have := (stair_inverse hm hu' v (n-1) j).mp hlast
      omega
  turn i _ j hj := stair_inverse hm
    (height_slope hv hv' hu (by omega : height n m u v ≠ 0)) v i j

theorem rem_lt (hm : 0 < m) (a : ℤ) : (a%m).toNat < m := by
  have := Int.emod_lt_of_pos a (by omega : (0:ℤ) < m)
  omega

#print axioms stair_tiles
#print axioms reduce_line
end Rectangles.Fast
