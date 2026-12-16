import PathCount

/- Six bits of state at every internal boundary. Both end states are fixed,
   so the enumeration contains precisely 2^(6*(k-1)) histories. -/
namespace Rectangles.Compact.Boundary
open Finset Rectangles.Subpower Carry

abbrev Flags := Bool × Bool
abbrev Pair := Fin 4 × Fin 4
abbrev State := Pair × Flags
abbrev History (k : ℕ) := Fin (k-1) → State
def start : State := ((0,0),false,false)
def finish : State := ((0,0),true,true)

theorem history_count (k : ℕ) : Fintype.card (History k) = 2^(6*(k-1)) := by
  rw [pow_mul]
  simp [History,State,Pair,Flags,Fintype.card_prod]

def get {k : ℕ} (s : State) (x : History k) : ℕ → State
  | 0 => s
  | j+1 => if h : j < k-1 then x ⟨j,h⟩ else finish

def update (s : State) (a d : ℕ) : Flags :=
  (s.2.1 || (a != 0), s.2.2 || (d != 0))

def localWeight (H N a b c d : ℕ) (s w : State) : ℕ :=
  if update s a d = w.2 then
    ways H N (a+c+s.1.1.val) w.1.1.val * ways H N (b+d+s.1.2.val) w.1.2.val
  else 0

def along (H k N a b c d : ℕ) (s : State) (x : History k) : ℕ :=
  ∏ j ∈ range k, localWeight H (digit H N j)
    (digit H a j) (digit H b j) (digit H c j) (digit H d j)
    (get s x j) (get s x (j+1))

def remaining (H k N a b c d : ℕ) (s : State) : ℕ :=
  if ((s.2.1 || flag H k a) && (s.2.2 || flag H k d)) = true then
    transfer H k N a c s.1.1.val * transfer H k N b d s.1.2.val
  else 0

lemma end_condition (H N a b c d : ℕ) (s : State) :
    remaining H 0 N a b c d s = if s = finish then 1 else 0 := by
  rcases s with ⟨⟨u,v⟩,f,g⟩
  simp only [remaining,flag,transfer,finish,Prod.mk.injEq,Bool.or_false,Bool.and_eq_true]
  split_ifs <;> simp_all

lemma next (H k N a b c d : ℕ) (s : State) :
    remaining H (k+1) N a b c d s =
    ∑ w : State, localWeight H (N%H) (a%H) (b%H) (c%H) (d%H) s w *
      remaining H k (N/H) (a/H) (b/H) (c/H) (d/H) w := by
  rw [Fintype.sum_prod_type]
  simp only [localWeight,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [Fintype.sum_prod_type]
  unfold remaining
  simp only [update,flag,← Bool.or_assoc]
  rw [transfer,transfer,← fin_range,← fin_range,sum_mul_sum]
  split <;> rename_i h
  · apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    simp only [h,ite_true]
    ring
  · simp [h]

lemma digit_step (H x j : ℕ) : digit H x (j+1) = digit H (x/H) j := by
  simp only [digit,pow_succ',Nat.div_div_eq_div_mul]

def extend {k : ℕ} (w : State) (x : History (k+1)) : History (k+2) :=
  Fin.cons (α:=fun _ => State) w x

lemma get_extend {k : ℕ} (s w : State) (x : History (k+1)) (j : ℕ) :
    get s (extend w x) (j+1) = get w x j := by
  cases j with
  | zero => simp [get,extend]
  | succ j =>
    by_cases hj : j < k
    · have h' : j+1 < k+2-1 := by omega
      rw [get,dite_eq_left h',get,dite_eq_left (show j < k+1-1 by omega)]
      exact Fin.cons_succ (α:=fun _ => State) w x ⟨j,hj⟩
    · simp [get,hj]

lemma along_extend (H k N a b c d : ℕ) (s w : State) (x : History (k+1)) :
    along H (k+2) N a b c d s (extend w x) =
    localWeight H (N%H) (a%H) (b%H) (c%H) (d%H) s w *
      along H (k+1) (N/H) (a/H) (b/H) (c/H) (d/H) w x := by
  rw [along,prod_range_succ',mul_comm,along]
  simp only [get_extend,digit_step]
  simp [get,digit]

theorem sum_along (H k N a b c d : ℕ) (s : State) (hk : 0 < k) :
    (∑ x : History k, along H k N a b c d s x) = remaining H k N a b c d s := by
  cases k with
  | zero => cases hk
  | succ k =>
    clear hk
    induction k generalizing s N a b c d with
    | zero =>
      rw [next]
      simp only [end_condition,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
      let _ : Unique (History 1) := ⟨⟨fun _ => start⟩,fun _ => funext (fun i => Fin.elim0 i)⟩
      rw [Fintype.sum_unique]
      simp [along,get,digit]
    | succ k ih =>
      let e : (State × History (k+1)) ≃ History (k+2) :=
        Fin.consEquiv (n:=k) (fun _ => State)
      rw [← e.sum_comp, Fintype.sum_prod_type, next]
      apply sum_congr rfl
      intro w _
      rw [← ih, mul_sum]
      apply sum_congr rfl
      intro x _
      exact along_extend H k N a b c d s w x

#print axioms history_count
#print axioms sum_along
end Rectangles.Compact.Boundary
