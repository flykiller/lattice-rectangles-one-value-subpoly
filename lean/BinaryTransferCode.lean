import BinarySupply

namespace Rectangles.Grid.Binary.CubeCode
open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} (z : Profile (2^m))

abbrev Raw := File (fun h r => Data (slotsFor h z) r ℤ)

def fields (h r : ℕ) : Codec (Data (slotsFor h z) r ℤ) :=
  let v := Codec.table (Link m) Codec.nat
  (v.dep (Y:=fun w => Addr (slotsFor h z) w → ℤ)
    (fun w => Codec.table (Addr (slotsFor h z) w) Codec.integer)).vector r

def squares {ι : Type} [Fintype ι] (f : ι → ℕ) := ∑ i, f i^2

lemma squares_cast {ι : Type} [Fintype ι] (f : ι → ℕ) :
    (squares f:ℝ) = norm2 f := by simp [squares,norm2]

lemma test_size (hm : 0 < m) (b : Demand m) (w : Lengths m) :
    2*m*squares w ≤ (m+1)*2^m*squares b ↔
      2*norm2 w ≤ (1+1/(m:ℝ)) * ((2^m:ℕ):ℝ) * norm2 b := by
  have he : (1+1/(m:ℝ))*((2^m:ℕ):ℝ)*norm2 b =
      ((m:ℝ)+1)*((2^m:ℕ):ℝ)*norm2 b/m := by
    field_simp
  rw [he,le_div_iff₀ (by positivity),← squares_cast,← squares_cast,mul_right_comm]
  exact_mod_cast Iff.rfl

def transfer (x : Raw z) := identity (x.scale:ℚ) x.data (fun a => (a:ℚ))

structure Good (x : Raw z) : Prop where
  dimension : 0 < m
  positive : 0 < x.step
  scale : 0 < x.scale
  nonempty : 0 < x.terms
  terms : x.terms ≤ 2^x.step
  small : ∀ a, 2*m*squares (x.data a).1 ≤ (m+1)*2^m*squares (slotsFor x.step z)
  basis : (transfer z x).checked

def item (x : Raw z) (hx : Good z x) : Item z where
  step := x.step
  positive := hx.positive
  cert := transfer z x
  test := hx.basis
  terms := (Fintype.card_fin x.terms).trans_le hx.terms
  label a := axis (x.data a).1
  edge a := direction (x.data a).1
  small a := by
    change 2*norm2 (widths (cube (x.data a).1)) ≤ _
    rw [energy]
    exact (test_size hx.dimension _ _).mp (hx.small a)

def decode := File.check (fields z) (Good z) (item z)

theorem bounds {k : ℕ} {u : Item z} (hd : decode z k = some u) :
    u.step < Nat.log 2 k ∧ Fintype.card u.cert.A < Nat.log 2 k := by
  obtain ⟨x,g,rfl,h1,_,h2⟩ := File.reads (fields z) _ (item z) hd
  exact ⟨h1,(Fintype.card_fin x.terms).trans_lt h2⟩

#print axioms test_size
#print axioms item
#print axioms bounds
end
end Rectangles.Grid.Binary.CubeCode
