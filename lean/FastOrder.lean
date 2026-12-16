import FastRegion

namespace Rectangles.Fast
open Finset

theorem ordered {α : Type} (s : Finset α) (key : α → ℕ) (f : α → α → ℤ)
    (hf : ∀ a b, f a b = f b a) :
    ∑ a ∈ s, ∑ b ∈ s, ord (key a) (key b) * f a b =
      ∑ a ∈ s, ∑ b ∈ s, f a b := by
  have he : (∑ a ∈ s, ∑ b ∈ s, ord (key a) (key b) * f a b) +
            (∑ a ∈ s, ∑ b ∈ s, ord (key a) (key b) * f a b) =
            2*(∑ a ∈ s, ∑ b ∈ s, f a b) := by
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [hf b a,← add_mul,ord_add]
  omega

theorem ordered_rev {α : Type} (s : Finset α) (key : α → ℕ) (f : α → α → ℤ)
    (hf : ∀ a b, f a b = f b a) :
    ∑ a ∈ s, ∑ b ∈ s, ord (key b) (key a) * f a b =
      ∑ a ∈ s, ∑ b ∈ s, f a b := by
  rw [sum_comm,← ordered s key f hf]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hf b a]

theorem test_swap (w : Three) (m p q g k : ℕ) :
    test w m p q g k = test w m g k p q := by
  have hx : X p q g k = X g k p q := by unfold X; ring
  have hy : Y p q g k = Y g k p q := by unfold Y; ring
  unfold test value side
  rw [hx,hy]

theorem test_xy (w : Three) (m x y : ℕ) :
    (if max x y ≤ m then w.dot (measure x y) else 0) =
    (if max y x ≤ m then w.dot (measure y x) else 0) := by
  have h : measure x y = measure y x := by simp [measure,add_comm,mul_comm]
  rw [max_comm,h]

theorem test_last (w : Three) (m p q g k : ℕ) :
    test w m p q g k = test w m p q k g := test_xy w m (X p q g k) (Y p q g k)

theorem test_first (w : Three) (m p q g k : ℕ) :
    test w m p q g k = test w m q p g k := by
  rw [test_swap,test_last,test_swap]

theorem reorder (w : Three) (m : ℕ) :
    ∑ p ∈ pos m, ∑ q ∈ pos m, ∑ k ∈ pos m, ∑ g ∈ pos m, marked w m p q g k =
      ∑ p ∈ pos m, ∑ q ∈ pos m, ∑ g ∈ pos m, ∑ k ∈ pos m,
        ord q p * (ord k g * test w m p q g k) := by
  let f (a b : ℕ × ℕ) :=
    ord a.2 a.1 * (ord b.2 b.1 * test w m a.1 a.2 b.1 b.2)
  have he : ∀ a b, f a b = f b a := by
    intro a b
    unfold f
    rw [test_swap]
    ring
  have hh := ordered (pos m ×ˢ pos m) Prod.fst f he
  simp only [sum_product,f] at hh
  rw [← hh]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => sum_congr rfl fun k _ => ?_
  unfold marked
  ring

theorem raw_exact (w : Three) (m : ℕ) :
    w.dot (raw m) =
      ∑ p ∈ pos m, ∑ q ∈ pos m, ∑ g ∈ pos m, ∑ k ∈ pos m, test w m p q g k := by
  rw [dot_region,reorder]
  have hs : ∀ p q, (∑ g ∈ pos m, ∑ k ∈ pos m, test w m p q g k) =
      ∑ g ∈ pos m, ∑ k ∈ pos m, test w m q p g k := by
    intro p q
    exact sum_congr rfl fun g _ => sum_congr rfl fun k _ => test_first w m p q g k
  rw [← ordered_rev (pos m) id _ hs]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [← mul_sum,id_eq]
  exact congrArg (ord q p * ·) (ordered_rev (pos m) id (test w m p q) (test_last w m p q))

#print axioms reorder
#print axioms raw_exact
end Rectangles.Fast
