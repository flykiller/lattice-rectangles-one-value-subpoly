import BinaryTestCounts

namespace Rectangles.Grid.Binary
open Finset
open scoped Classical
noncomputable section

namespace Codec
variable {α ι : Type} [Fintype ι] {y : ℕ}

lemma in_vector (a : Codec α) {r : ℕ} (x : Fin r → α) (j : Fin r)
    (hy : y ∈ a.write (x j)) : y ∈ (a.vector r).write x := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    change y ∈ a.write (x 0) ++ (a.vector r).write (Fin.tail x)
    rw [List.mem_append]
    cases j using Fin.cases with
    | zero => exact Or.inl hy
    | succ i => exact Or.inr (ih (Fin.tail x) i hy)

lemma in_table (a : Codec α) (x : ι → α) (i : ι)
    (hy : y ∈ a.write (x i)) : y ∈ (table ι a).write x := by
  let e := Fintype.equivFin ι
  apply in_vector a (fun j => x (e.symm j)) (e i)
  simpa only [Equiv.symm_apply_apply] using hy

lemma abs_at_most (z : ℤ) : z.natAbs ≤ sign z := by
  cases z <;> simp [sign] <;> omega

end Codec

lemma File.small_field {D : ℕ → ℕ → Type} (f : ∀ h r, Codec (D h r))
    {x : File D} {t v : ℕ} (ht : (File.layout f).pack x ≤ t)
    (hv : v ∈ (f x.step x.terms).write x.data) : v ≤ t := by
  exact (Unary.field_le (xs:=(File.layout f).write x) (by simp [File.layout,hv])).trans ht

namespace CubeCode
variable {m t : ℕ} {z : Profile (2^m)} {x : Raw z}

theorem lengths_fit (ht : (File.layout (fields z)).pack x ≤ t)
    (a : Fin x.terms) (i : Link m) : (x.data a).1 i ≤ t := by
  apply File.small_field _ ht
  apply Codec.in_vector _ _ a
  apply List.mem_append_left
  exact Codec.in_table Codec.nat (x.data a).1 i (by simp [Codec.nat])

theorem coefficients_fit (ht : (File.layout (fields z)).pack x ≤ t)
    (a : Fin x.terms) (i : Addr (slotsFor x.step z) (x.data a).1) :
    ((x.data a).2 i).natAbs ≤ t := by
  apply (Codec.abs_at_most _).trans
  apply File.small_field _ ht
  apply Codec.in_vector _ _ a
  apply List.mem_append_right
  exact Codec.in_table Codec.integer (x.data a).2 i (by simp [Codec.integer])

theorem tests_fit (ht : (File.layout (fields z)).pack x ≤ t)
    (hm : 2^m ≤ t) (a : Fin x.terms) :
    Fintype.card (lines (slotsFor x.step z)).Row *
    Fintype.card ((cube (x.data a).1).E → Bool) ≤ Tasks.tests t := by
  have hh := (File.header (fields z) x).1
  exact Tasks.transfer_tests _ _ hm
    (hh.le.trans ((Nat.log_le_self _ _).trans ht)) (lengths_fit ht a)

#print axioms lengths_fit
#print axioms coefficients_fit
#print axioms tests_fit
end CubeCode

namespace SquareCode
variable {t : ℕ} {x : Raw}

theorem coefficients_fit (ht : (File.layout fields).pack x ≤ t)
    (a : Fin x.terms) (i : Cell x.step) :
    ((x.data a).1 i).natAbs ≤ t ∧ ((x.data a).2.1 i).natAbs ≤ t ∧
    ((x.data a).2.2 i).natAbs ≤ t := by
  have he (f : Cell x.step → ℤ) := Codec.in_table Codec.integer f i
    (y:=Codec.sign (f i)) (by simp [Codec.integer])
  refine ⟨(Codec.abs_at_most _).trans ?_,(Codec.abs_at_most _).trans ?_,
    (Codec.abs_at_most _).trans ?_⟩
  all_goals
    apply File.small_field fields ht
    apply Codec.in_vector _ _ a
  · exact List.mem_append_left _ (he (x.data a).1)
  · exact List.mem_append_right _ (List.mem_append_left _ (he (x.data a).2.1))
  · exact List.mem_append_right _ (List.mem_append_right _ (he (x.data a).2.2))

theorem tests_fit (ht : (File.layout fields).pack x ≤ t) :
    (Fintype.card (Fin (2^x.step)))^6 ≤ Tasks.tests t :=
  Tasks.square_tests ((File.header fields x).1.le.trans ((Nat.log_le_self _ _).trans ht))

#print axioms coefficients_fit
#print axioms tests_fit
end SquareCode
end
end Rectangles.Grid.Binary
