import BinaryFields

namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

namespace File
variable {D : ℕ → ℕ → Type} {Y : Type 1} (f : ∀ h r, Codec (D h r))
    (ok : File D → Prop) (make : ∀ x, ok x → Y)

def check (k : ℕ) : Option Y :=
  let v := layout f
  let x := v.unpack k
  if h : v.pack x = k ∧ ok x then some (make x h.2) else none

theorem accepts (x : File D) (hx : ok x) :
    (check f ok make ((layout f).pack x)).isSome = true := by
  simp [check,Codec.roundtrip,hx]

theorem reads {k : ℕ} {y : Y} (h : check f ok make k = some y) :
    ∃ x : File D, ∃ hx : ok x, y = make x hx ∧
      x.step < Nat.log 2 k ∧ x.scale < Nat.log 2 k ∧ x.terms < Nat.log 2 k := by
  rw [check] at h
  split at h
  next hh =>
    refine ⟨_,hh.2,(Option.some.inj h).symm,?_⟩
    have hu := header f ((layout f).unpack k)
    rw [hh.1] at hu
    exact hu
  · contradiction

end File

theorem denominator {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ g : ι → ℤ, ∀ i, (g i : ℚ) = (d:ℚ)*f i := by
  let d := ∏ i, (f i).den
  have hd : 0 < d := prod_pos fun i _ => (f i).den_pos
  have h (i : ι) : ∃ k : ℕ, d = (f i).den * k :=
    dvd_prod_of_mem (fun j => (f j).den) (mem_univ i)
  choose k hk using h
  refine ⟨d,hd,fun i => (k i:ℤ)*(f i).num,fun i => ?_⟩
  rw [hk i]
  push_cast
  rw [mul_comm ((f i).den:ℚ),mul_assoc,Rat.den_mul_eq_num]

#print axioms File.accepts
#print axioms File.reads
#print axioms denominator
end
end Rectangles.Grid.Binary
