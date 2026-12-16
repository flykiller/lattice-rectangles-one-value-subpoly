import RowDecoding

namespace Rectangles.Compact.Network
open Finset Rectangles.Subpower Carry Decoding
noncomputable section

def width (r b : ℕ) := b + r*sampleBits r
abbrev Stream (r b : ℕ) := Fin r → Fin (2*r+1) → Word (width r b)
abbrev Wires (r b : ℕ) := (Stream r b × Stream r b) × (Stream r b × Stream r b)

variable {r b : ℕ}

def sendWord (r b : ℕ) (x : Word (r*(r*b))) : Stream r b :=
  fun u j => ⟨packet r b x.val u.val (j.val+1),
     packet_fits (sample_fits r) (show j.val+1 ≤ 2*r+1 from j.isLt)⟩

theorem word_injective (r b : ℕ) : Function.Injective (sendWord r b) := by
  intro x y he
  apply Fin.ext
  apply packets_injective (r:=r) (b:=b) x.isLt y.isLt
  intro u hu j hj
  exact congrArg Fin.val (congrFun (congrFun he ⟨u,hu⟩) ⟨j,by omega⟩)

def send (z : FourWords r b) : Wires r b :=
  ((sendWord r b z.1.1,sendWord r b z.1.2),(sendWord r b z.2.1,sendWord r b z.2.2))

theorem send_injective (r b : ℕ) : Function.Injective (@send r b) := by
  intro x y h
  simp only [send,Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (word_injective r b h.1.1) (word_injective r b h.1.2))
    (Prod.ext (word_injective r b h.2.1) (word_injective r b h.2.2))

def aggregate (s : Stream r b) (j : Fin (2*r+1)) :=
  ∑ u : Fin r, (s u j).val * (2^b)^u.val

theorem aggregate_send (z : Word (r*(r*b))) (j : Fin (2*r+1)) :
    aggregate (sendWord r b z) j = column r b z.val (j.val+1) :=
  fin_range r (fun u => packet r b z.val u (j.val+1) * (2^b)^u)

def columns (s : Wires r b) : Prop :=
  ∀ j : Fin (2*r+1), aggregate s.1.1 j * aggregate s.2.1 j ≡
    aggregate s.1.2 j * aggregate s.2.2 j [MOD 2^(r*b)-(j.val+1)]

theorem columns_send (z : FourWords r b) :
    columns (send z) ↔ columnTest r b z.1.1.val z.1.2.val z.2.1.val z.2.2.val = true := by
  rw [test_correct]
  simp only [columns,send,aggregate_send,checks,mem_range]
  exact ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j.val j.isLt⟩

def rowWeight (n : ℕ) (z : FourWords r b) :=
  let H := 2^b
  let k := r*r
  if (flag H k z.1.1.val && flag H k z.2.2.val) = true then
    transfer H k (n-1) z.1.1.val z.2.1.val 0 *
    transfer H k (n-1) z.1.2.val z.2.2.val 0
  else 0

def rows (n : ℕ) (s : Wires r b) : ℕ := by
  classical
  exact ∑ z : FourWords r b, if send z = s then rowWeight n z else 0

def tests (s : Wires r b) : ℕ := by
  classical
  exact if columns s then 1 else 0

theorem row_inverse (n : ℕ) (z : FourWords r b) : rows n (send z) = rowWeight n z := by
  classical
  simp [rows,(send_injective r b).eq_iff]

theorem row_reject (n : ℕ) (s : Wires r b) (hs : ∀ z, send z ≠ s) : rows n s = 0 := by
  classical
  simp [rows,hs]

theorem line (n : ℕ) (z : FourWords r b) :
    rowWeight n z * tests (send z) = lineWeight n r b z := by
  classical
  simp only [rowWeight,tests,lineWeight,columns_send,Bool.and_eq_true]
  split_ifs <;> simp_all

theorem network_sum (n r b : ℕ) :
    (∑ s : Wires r b, rows n s * tests s) = ∑ z : FourWords r b, lineWeight n r b z := by
  classical
  simp only [rows,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simpa using line n z

theorem network_exact {n : ℕ} (hn : 0 < n) :
    let r := chunks (bits n)
    let b := digitBits (bits n) r
    (∑ s : Wires r b, rows n s * tests s) = (Geometry.rectangles n).card := by
  dsimp only
  rw [network_sum]
  exact transferCount_exact hn

#print axioms send_injective
#print axioms row_inverse
#print axioms network_exact
end
end Rectangles.Compact.Network
