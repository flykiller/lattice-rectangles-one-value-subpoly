import BinaryBlockExistence
import BinaryTransferExistence

namespace Rectangles.Grid.Binary
open Filter
noncomputable section

/-- A fixed pair of decoders. No table of certificates is supplied. -/
def codes : Codes where
  square := SquareCode.decode
  transfer _ := CubeCode.decode
  block_size h := ⟨(SquareCode.bounds h).1.le.trans (Nat.log_le_self _ _),
                     (SquareCode.bounds h).2.le.trans (Nat.log_le_self _ _)⟩
  item_size h := (CubeCode.bounds _ h).1.le.trans (Nat.log_le_self _ _)

theorem available (hs : SquareCode.RankUpper) (ht : CubeCode.Conversion) :
    codes.Available := fun _ hm => ⟨SquareCode.succeeds hs hm,CubeCode.succeeds ht hm⟩

theorem decoded_short {t m : ℕ} {b : Book m} (h : codes.lookup t m = some b) :
    b.short (Nat.log 2 t) ∧
      ∀ z, Fintype.card (b.byProfile z).cert.A ≤ Nat.log 2 t := by
  rw [Codes.lookup] at h
  split at h
  · contradiction
  next v hv =>
    split at h
    next hh =>
      obtain ⟨k,hk,hs⟩ := scanned hv
      have hl := SquareCode.bounds hs
      have hw (z : Profile (2^m)) :
          let a := (scan (codes.transfer m z) t).get (hh z)
          a.step ≤ Nat.log 2 t ∧ Fintype.card a.cert.A ≤ Nat.log 2 t := by
        obtain ⟨j,hj,hj'⟩ := scanned (Option.some_get (hh z)).symm
        have hq := CubeCode.bounds z hj'
        exact ⟨hq.1.le.trans (Nat.log_mono_right hj),hq.2.le.trans (Nat.log_mono_right hj)⟩
      cases h
      exact ⟨⟨hl.1.le.trans (Nat.log_mono_right hk),hl.2.le.trans (Nat.log_mono_right hk),
                fun z => (hw z).1⟩,fun z => (hw z).2⟩
    · contradiction

#print axioms codes
#print axioms available
#print axioms decoded_short
end
end Rectangles.Grid.Binary
