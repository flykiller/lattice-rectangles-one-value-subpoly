import Circuit

/- Counts for a rectangular product. The first count is for products at
   the leaves. The second charges also linear arithmetic, normalisation
   and copying both ways when reindexing or padding a matrix. -/
namespace Rectangles.Grid.Fast
noncomputable section

def area (I J K : Type) [Fintype I] [Fintype J] [Fintype K] :=
  Fintype.card I * Fintype.card J + Fintype.card J * Fintype.card K +
  Fintype.card I * Fintype.card K

inductive Counts : {I J K : Type} → [Fintype J] → Circuit I J K → ℕ → ℕ → Prop where
  | plain (I J K : Type) [Fintype I] [Fintype J] [Fintype K] :
      Counts (.plain I J K) (Fintype.card I * Fintype.card J * Fintype.card K)
        (2 * (Fintype.card I * Fintype.card J * Fintype.card K))
  | rename {I J K U V W : Type} [Fintype J] [Fintype U] [Fintype V] [Fintype W]
      (r : I ≃ U) (s : J ≃ V) (c : K ≃ W)
      {next : Circuit U V W} {p a : ℕ} (h : Counts next p a) :
      Counts (.rename r s c next) p (a + 2 * area U V W)
  | pad {I J K U V W : Type} [Fintype J] [Fintype U] [Fintype V] [Fintype W]
      (r : I ↪ U) (s : J ↪ V) (c : K ↪ W)
      {next : Circuit U V W} {p a : ℕ} (h : Counts next p a) :
      Counts (.pad r s c next) p (a + 2 * area U V W)
  | block (b : Certificate) {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
      {next : Circuit U V W} {p a : ℕ} (h : Counts next p a) :
      Counts (.useBlock b next) (Fintype.card b.R * p)
        (Fintype.card b.R * a + (2*Fintype.card b.R+1) * area (b.I × U) (b.J × V) (b.K × W))

structure SquareBlock (m : ℕ) where
  b : Certificate
  h : ℕ
  positive : 0 < h
  left : Fintype.card b.I = 2^h
  middle : Fintype.card b.J = 2^h
  right : Fintype.card b.K = 2^h
  low : 2^(2*h) ≤ Fintype.card b.R
  high : (Fintype.card b.R)^(4*m) ≤ 2^(h*(9*m+4))

namespace SquareBlock
variable {m : ℕ} (b : SquareBlock m)

abbrev rank := Fintype.card b.b.R
abbrev Side (w : ℕ) := Fin (2^w)
abbrev Square (w : ℕ) := Circuit (Side w) (Side w) (Side w)
def repeatSize (d u : ℕ) := b.h*d+u
def products (d u : ℕ) := b.rank^d * 2^(3*u)
def factor (d : ℕ) := 2 + d * (6*b.rank+9)

lemma side_card (w : ℕ) : Fintype.card (Side w) = 2^w := Fintype.card_fin _

lemma side_area (w : ℕ) : area (Side w) (Side w) (Side w) = 3*2^(2*w) := by
  simp only [area,side_card,pow_mul']
  ring

lemma next_card {I : Type} [Fintype I] (h : Fintype.card I = 2^b.h) (d u : ℕ) :
    Fintype.card (Side (b.repeatSize (d+1) u)) = Fintype.card (I × Side (b.repeatSize d u)) := by
  rw [side_card,Fintype.card_prod,h,side_card,← pow_add]
  congr 1
  unfold repeatSize
  ring

lemma next_area (d u : ℕ) :
    area (b.b.I × Side (b.repeatSize d u)) (b.b.J × Side (b.repeatSize d u))
      (b.b.K × Side (b.repeatSize d u)) = 3*2^(2*b.repeatSize (d+1) u) := by
  rw [← side_area]
  simp only [area,← b.next_card b.left,← b.next_card b.middle,← b.next_card b.right]

theorem products_lower (d u : ℕ) :
    2^(2*b.repeatSize d u) ≤ b.products d u := by
  have he : 2 * b.repeatSize d u = 2*b.h*d + 2*u := by unfold repeatSize; ring
  rw [he,pow_add,pow_mul _ (2*b.h)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left b.low d)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

theorem products_upper (d u : ℕ) (hu : u < b.h) :
    (b.products d u)^(4*m) ≤ 2^((9*m+4)*b.repeatSize d u + 12*m*b.h) := by
  have he : b.h*(9*m+4)*d + 3*u*(4*m) ≤ (9*m+4)*b.repeatSize d u + 12*m*b.h := by
    unfold repeatSize
    have hh := Nat.mul_le_mul_left (12*m) hu.le
    nlinarith
  rw [products,mul_pow,← pow_mul b.rank,pow_mul _ d,← pow_mul (2:ℕ)]
  rw [show (b.rank^d)^(4*m) = (b.rank^(4*m))^d by rw [← pow_mul,← pow_mul,Nat.mul_comm]]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b.high d)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) he

#print axioms products_lower
#print axioms products_upper
end SquareBlock
end
end Rectangles.Grid.Fast
