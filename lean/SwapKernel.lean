import Ports

namespace Rectangles.Grid
open Finset
open scoped Classical
noncomputable section

/-- Two equalities in a rectangle, with a choice of cut *after* the
    coefficient is fixed. The same scale applies to every input. -/
structure SwapKernel (A B : Type) where
  count : ℕ
  scale : ℚ
  pos : 0 < scale
  rank : Bool → Fin count → ℕ
  value : Fin count → A → B → B → A → ℚ
  left : (row : Bool) → (i : Fin count) → A → B → Fin (rank row i) → ℚ
  right : (row : Bool) → (i : Fin count) → B → A → Fin (rank row i) → ℚ
  total : ∀ x y u v, ∑ i, value i x y u v = scale * (if x=v ∧ y=u then 1 else 0)
  cut : ∀ row i x y u v, value i x y u v =
    ∑ j, left row i x (if row then y else u) j * right row i (if row then u else y) v j

variable {A B : Type} {h k : ℕ}

/-- The kernel exists for every pair of independent injections, so the
    construction does not rely on any particular ordering of partitions. -/
def oscillator (a : A ↪ h.Partition) (b : B ↪ k.Partition) : SwapKernel A B where
  count := span h k + 1
  scale := h.factorial
  pos := by exact_mod_cast Nat.factorial_pos h
  rank row i := ranks (2*h) (upper row i)
  value i x y u v := term i (a x) (b y) (b u) (a v)
  left row i x y := left row i (a x) (b y)
  right row i u v := right row i (b u) (a v)
  total x y u v := by
    classical
    rw [term_sum]
    simp [mul_ite]
  cut row i x y u v := by
    rw [port_cut row]
    cases row <;> rfl

def alphabet {n h : ℕ} (hcap : n ≤ partCount h) : Fin n ↪ h.Partition :=
  (Fin.castLEEmb hcap).trans (Fintype.equivFin _).symm.toEmbedding

def words {a b h k : ℕ} (ha : 2^a ≤ partCount h) (hb : 2^b ≤ partCount k) :
    SwapKernel (Fin (2^a)) (Fin (2^b)) := oscillator (alphabet ha) (alphabet hb)

theorem words_exact {a b h k : ℕ} (ha : 2^a ≤ partCount h) (hb : 2^b ≤ partCount k)
    (x v : Fin (2^a)) (y u : Fin (2^b)) :
    (∑ i, (words ha hb).value i x y u v) =
    if x=v ∧ y=u then (h.factorial:ℚ) else 0 := by
  rw [SwapKernel.total]
  split
  next => simp [words,oscillator]
  next => simp

theorem words_rank {a b h k : ℕ} (ha : 2^a ≤ partCount h) (hb : 2^b ≤ partCount k)
    (row : Bool) (i : Page h k) :
    (words ha hb).rank row i =
    ∑ j ∈ Icc (upper row i-2*h) (upper row i), Fintype.card (Nat.Partition j) := rfl

#print axioms oscillator
#print axioms words_exact
#print axioms words_rank
end
end Rectangles.Grid
