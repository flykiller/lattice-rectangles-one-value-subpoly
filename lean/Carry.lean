import CompactCount

/- The two coordinates use identical radix-H subtraction automata.
   The predicates below include the formal count of legal position digits. -/
namespace Rectangles.Compact.Carry
open Finset

def borrow (H D z : ℕ) := (z+(H-1-D))/H

theorem borrow_le {H D : ℕ} (hD : D < H) (z k : ℕ) :
    borrow H D z ≤ k ↔ z ≤ k*H + D := by
  rw [borrow,Nat.div_le_iff_le_mul (by omega)]
  omega

theorem two_bits {H D a c x v : ℕ} (hD : D < H) (ha : a < H) (hc : c < H)
    (hx : x < H) (hv : v < 4) : borrow H D (a+c+x+v) < 4 := by
  rw [show (4:ℕ) = 3+1 by rfl,Nat.lt_succ_iff]
  rw [borrow_le hD]
  omega

/-- Count a half-open interval of digits, with both ends clipped to [0,H]. -/
def cutoff (H D z k : ℕ) := min H (k*H + D + 1 - z)

def ways (H D z : ℕ) : ℕ → ℕ
  | 0 => cutoff H D z 0
  | k+1 => cutoff H D z (k+1) - cutoff H D z k

lemma low (H D z k : ℕ) (hD : D < H) :
    ((range H).filter fun x => borrow H D (z+x) ≤ k) = range (cutoff H D z k) := by
  ext x
  simp only [mem_filter,mem_range,borrow_le hD,cutoff,lt_min_iff]
  omega

theorem ways_correct (H D z k : ℕ) (hD : D < H) :
    ((range H).filter fun x => borrow H D (z+x) = k).card = ways H D z k := by
  cases k with
  | zero =>
    simpa only [Nat.le_zero,card_range,ways] using congrArg Finset.card (low H D z 0 hD)
  | succ k =>
    have h : ((range H).filter fun x => borrow H D (z+x) = k+1) =
        range (cutoff H D z (k+1)) \ range (cutoff H D z k) := by
      rw [← low _ _ _ _ hD,← low _ _ _ _ hD]
      ext x
      simp only [mem_filter,mem_sdiff,mem_range]
      by_cases hx : x < H
      · simp only [hx,true_and]; omega
      · simp [hx]
    rw [h,card_sdiff_of_subset,card_range,card_range,ways]
    apply range_mono
    unfold cutoff
    rw [Nat.succ_mul]
    omega

def step (H N a c x v : ℕ) :=
  borrow H (N%H) (a%H + c%H + x%H + v)

lemma step_two_bits {H v : ℕ} (hh : 0 < H) (hv : v < 4) (N a c x : ℕ) :
    step H N a c x v < 4 :=
  two_bits (Nat.mod_lt _ hh) (Nat.mod_lt _ hh) (Nat.mod_lt _ hh) (Nat.mod_lt _ hh) hv

lemma step_iff {H : ℕ} (hh : 0 < H) (N a c x v : ℕ) :
    a/H + c/H + x/H + step H N a c x v ≤ N/H ↔ a+c+x+v ≤ N := by
  let z := a%H+c%H+x%H+v
  let q := a/H+c/H+x/H
  have he : z+q*H = a+c+x+v := by
    unfold z q
    simp only [Nat.add_mul]
    rw [Nat.mul_comm (a/H),Nat.mul_comm (c/H),Nat.mul_comm (x/H)]
    have := Nat.mod_add_div a H
    have := Nat.mod_add_div c H
    have := Nat.mod_add_div x H
    omega
  change q + borrow H (N%H) z ≤ N/H ↔ _
  rw [Nat.add_comm q, show borrow H (N%H) z + q = borrow H (N%H) (z+q*H) by
    unfold borrow
    rw [Nat.add_right_comm z (q*H),Nat.add_mul_div_right _ _ hh], he,
    borrow_le (Nat.mod_lt _ hh),Nat.mul_comm (N/H),Nat.div_add_mod]

def run (H : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, v => v
  | k+1,N,a,c,x,v =>
      run H k (N/H) (a/H) (c/H) (x/H) (step H N a c x v)

theorem run_correct {H : ℕ} (hh : 0 < H) (k N a c x v : ℕ) :
    a/H^k + c/H^k + x/H^k + run H k N a c x v ≤ N/H^k ↔ a+c+x+v ≤ N := by
  induction k generalizing N a c x v with
  | zero => simp [run]
  | succ k ih =>
    rw [run,pow_succ',← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,ih,step_iff hh]

theorem terminal {H k N a c x : ℕ} (hh : 0 < H) (hn : N < H^k)
    (ha : a < H^k) (hc : c < H^k) (hx : x < H^k) :
    run H k N a c x 0 = 0 ↔ a+c+x ≤ N := by
  simpa only [Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hc,Nat.div_eq_of_lt hx,
    Nat.div_eq_of_lt hn,Nat.zero_add,Nat.add_zero,Nat.le_zero] using
    run_correct hh k N a c x 0

def flag (H : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | k+1,a => (a%H != 0) || flag H k (a/H)

lemma shrink {H k a : ℕ} (hh : 0 < H) (ha : a < H^(k+1)) :
    a/H < H^k := by
  rwa [Nat.div_lt_iff_lt_mul hh,← pow_succ]

theorem flag_correct {H k a : ℕ} (hh : 0 < H) (ha : a < H^k) :
    flag H k a = true ↔ 0 < a := by
  induction k generalizing a with
  | zero => simp only [pow_zero] at ha; simp [flag, show a=0 by omega]
  | succ k ih =>
    simp only [flag,Bool.or_eq_true,bne_iff_ne,ih (shrink hh ha)]
    have := Nat.mod_add_div a H
    by_cases hz : a = 0
    · simp [hz]
    by_cases hd : a/H = 0
    · rw [hd,Nat.mul_zero] at this
      omega
    · exact iff_of_true (Or.inr (Nat.pos_of_ne_zero hd)) (Nat.pos_of_ne_zero hz)

#print axioms ways_correct
#print axioms step_two_bits
#print axioms terminal
#print axioms flag_correct
end Rectangles.Compact.Carry
