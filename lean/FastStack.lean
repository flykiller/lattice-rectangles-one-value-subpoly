import FastFloor

namespace Rectangles.Fast

structure Layer where
  n : ℕ
  t : ℤ
  v : ℤ
  h : ℕ
  deriving Repr

def Layer.step (l : Layer) (s : Six) := addLine l.n l.t l.v (turn l.n l.h s)

def stack (n m : ℕ) (a b : ℤ) : List Layer :=
  if _hm : 0 < m then
    let u := a%m
    let v := b%m
    let h := height n m u v
    ⟨n,a/m,b/m,h⟩ :: (if h = 0 then [] else stack h u.toNat m (m-v+u-1))
  else []
termination_by m
decreasing_by exact rem_lt _hm a

def stackRun (n m : ℕ) (a b : ℤ) :=
  (stack n m a b).reverse.foldl (fun s l => l.step s) zero

theorem stack_moments (n m : ℕ) (a b : ℤ) :
    (stack n m a b).foldr Layer.step zero = moments n m a b := by
  induction m using Nat.strong_induction_on generalizing n a b with
  | ind m ih =>
    rw [stack,moments]
    split
    · next hm =>
      simp only [List.foldr_cons,Layer.step]
      split
      · rfl
      · rw [ih _ (rem_lt hm a)]
    · rfl

theorem stack_ok (n m : ℕ) (a b : ℤ) (hm : 0 < m) :
    stackRun n m a b = totals n (stair m a b) := by
  rw [← moments_ok n m a b hm,← stack_moments,stackRun,List.foldl_reverse]

theorem potential {m r : ℕ} (hr : 0 < r) (hrm : r < m) :
    2 * (r + m%r)^2 ≤ (m+r)^2 := by
  have ha := Nat.mod_lt m hr
  have hb : m%r ≤ m-r := by
    rw [Nat.mod_eq_sub_mod hrm.le]
    exact Nat.mod_le _ _
  have hx : 3*(r+m%r) ≤ 2*(m+r) := by omega
  nlinarith only [Nat.pow_le_pow_left hx 2, Nat.zero_le ((r+m%r)^2)]

theorem stack_exp (n m : ℕ) (a b : ℤ) (hm : 0 < m) :
    2^(stack n m a b).length ≤ 2*(m+(a%m).toNat)^2 := by
  induction m using Nat.strong_induction_on generalizing n a b with
  | ind m ih =>
    rw [stack,dite_eq_left hm]
    simp only [List.length_cons,pow_succ]
    split
    · simp only [List.length_nil,pow_zero]
      have ht : 1 ≤ (m+(a%m).toNat)^2 := Nat.one_le_pow _ _ (by omega)
      exact (show 1*2 ≤ 2*1 by decide).trans (Nat.mul_le_mul_left 2 ht)
    · next hn =>
      have hr : 0 < (a%m).toNat := by
        have := height_slope (Int.emod_nonneg b (by omega))
          (Int.emod_lt_of_pos b (by omega)) (Int.emod_nonneg a (by omega)) hn
        omega
      have hh := ih _ (rem_lt hm a) (height n m (a%m) (b%m)) m
        (m-b%m+a%m-1) hr
      rw [← Int.natCast_emod,Int.toNat_natCast] at hh
      exact (Nat.mul_le_mul_right 2 (hh.trans (potential hr (rem_lt hm a)))).trans_eq (mul_comm _ _)

theorem stack_length (n m : ℕ) (a b : ℤ) (hm : 0 < m) :
    (stack n m a b).length ≤ 2*m.log2+4 := by
  have hu : m+(a%m).toNat < 2^(m.log2+2) := by
    rw [show m.log2+2 = m.log2+1+1 by omega,pow_succ]
    have := rem_lt hm a
    have := Nat.lt_log2_self (n:=m)
    omega
  have he := (stack_exp n m a b hm).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hu (by decide : 2 ≠ 0)) (by decide))
  rw [← pow_mul,mul_comm 2,← pow_succ,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at he
  omega

#print axioms stack_ok
#print axioms stack_length
end Rectangles.Fast
