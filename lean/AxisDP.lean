import CubeMean

namespace Rectangles.Grid.AxisDP
open Finset
noncomputable section

variable {I : Type} [DecidableEq I]

def Valid : Finset I → List I → Prop
  | s, [] => s = ∅
  | s, i :: t => i ∈ s ∧ Valid (s.erase i) t

theorem valid_iff (s : Finset I) (t : List I) :
    Valid s t ↔ t.Nodup ∧ t.toFinset = s := by
  induction t generalizing s with
  | nil => simp [Valid,eq_comm]
  | cons i t ih =>
    rw [Valid,ih,List.nodup_cons,List.toFinset_cons]
    constructor
    · rintro ⟨hi,ht,h⟩
      have hh : i ∉ t.toFinset := by rw [h]; exact notMem_erase _ _
      exact ⟨⟨by simpa using hh,ht⟩,by rw [h,insert_erase hi]⟩
    · rintro ⟨⟨hi,ht⟩,rfl⟩
      exact ⟨mem_insert_self _ _,ht,by simp [hi]⟩

variable (cost : Finset I → I → ℝ)

def peak : Finset I → List I → ℝ
  | _, [] => 0
  | s, i :: t => max (cost s i) (peak (s.erase i) t)

#print axioms valid_iff
end
end Rectangles.Grid.AxisDP
