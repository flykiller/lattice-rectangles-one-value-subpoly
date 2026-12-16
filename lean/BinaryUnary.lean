import BinarySearch

/- Binary code with an initial one; the number a is a run of a ones
   and a zero. The decoder reads most significant bits first. -/
namespace Rectangles.Grid.Binary.Unary

def ones (k : ℕ) : ℕ → ℕ
  | 0 => k
  | a+1 => Nat.bit true (ones k a)

def push (k a : ℕ) := Nat.bit false (ones k a)
def encode (l : List ℕ) := l.foldl push 1

abbrev State := List ℕ × ℕ
def tick (b : Bool) (k : ℕ) (s : State) : State :=
  if k = 0 then ([],0) else
  if b then (s.1,s.2+1) else (s.2::s.1,0)

def state := Nat.binaryRec (motive:=fun _ => State) ([],0) tick
def decode (k : ℕ) := (state k).1.reverse

lemma state_step (b k) : state (Nat.bit b k) = tick b k (state k) :=
  Nat.binaryRec_eq b k (Or.inl rfl)

lemma ones_pos {k : ℕ} (hk : 0 < k) (a : ℕ) : 0 < ones k a := by
  cases a with
  | zero => exact hk
  | succ a => rw [ones,Nat.bit_true]; exact Nat.succ_pos _

lemma push_pos {k : ℕ} (hk : 0 < k) (a : ℕ) : 0 < push k a := by
  rw [push,Nat.bit_false]
  exact Nat.mul_pos (by decide) (ones_pos hk a)

lemma state_run {k : ℕ} {l : List ℕ} (hk : 0 < k) (he : state k = (l,0)) (a : ℕ) :
    state (ones k a) = (l,a) := by
  induction a with
  | zero => exact he
  | succ a ih =>
    rw [ones,state_step,ih]
    simp [tick,(ones_pos hk a).ne']

lemma state_push {k : ℕ} {l : List ℕ} (hk : 0 < k) (he : state k = (l,0)) (a : ℕ) :
    state (push k a) = (a::l,0) := by
  rw [push,state_step,state_run hk he]
  simp [tick,(ones_pos hk a).ne']

lemma state_list (xs : List ℕ) {k : ℕ} {l : List ℕ} (hk : 0 < k)
    (he : state k = (l,0)) :
    state (xs.foldl push k) = (xs.reverse ++ l,0) := by
  induction xs generalizing k l with
  | nil => simpa
  | cons a xs ih =>
    rw [List.foldl_cons,ih (push_pos hk _) (state_push hk he a)]
    simp

theorem decoded (xs : List ℕ) : decode (encode xs) = xs := by
  have he : state 1 = ([],0) := by
    change state (Nat.bit true 0) = _
    rw [state_step]
    rfl
  simp [decode,encode,state_list xs (by decide) he]

def size (xs : List ℕ) := (xs.map Nat.succ).sum

lemma ones_bound (k a : ℕ) : 2^a * k ≤ ones k a := by
  induction a with
  | zero => simp [ones]
  | succ a ih =>
    rw [ones,Nat.bit_true,pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans (Nat.le_succ _)

lemma word_bound (k : ℕ) (xs : List ℕ) :
    2^size xs * k ≤ xs.foldl push k := by
  induction xs generalizing k with
  | nil => simp [size]
  | cons a xs ih =>
    have h : 2^(a+1)*k ≤ push k a := by
      rw [push,Nat.bit_false,pow_succ',mul_assoc]
      exact Nat.mul_le_mul_left 2 (ones_bound k a)
    rw [List.foldl_cons,show size (a::xs) = size xs + (a+1) by simp [size,add_comm],
      pow_add,mul_assoc]
    exact (Nat.mul_le_mul_left _ h).trans (ih _)

lemma binary_length (xs : List ℕ) : size xs ≤ Nat.log 2 (encode xs) :=
  Nat.le_log_of_pow_le (by decide) (by simpa [encode] using word_bound 1 xs)

lemma field {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) :
    x < Nat.log 2 (encode xs) := by
  apply lt_of_lt_of_le _ (binary_length xs)
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [show size (a::xs) = a+1+size xs by simp [size]]
    rcases List.mem_cons.mp hx with rfl|hs
    · omega
    · exact lt_of_lt_of_le (ih hs) (Nat.le_add_left _ _)

lemma field_le {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) : x ≤ encode xs :=
  (field hx).le.trans (Nat.log_le_self _ _)

#print axioms decoded
#print axioms binary_length
#print axioms field_le
end Rectangles.Grid.Binary.Unary
