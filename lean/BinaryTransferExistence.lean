import BinaryMotif
import BinaryIntegral

namespace Rectangles.Grid.Binary.CubeCode
open Filter
open scoped Classical
noncomputable section

theorem succeeds (hc : Conversion) {m : ℕ} (hm : 0 < m) (z : Profile (2^m)) :
    ∃ k, (decode z k).isSome = true := by
  obtain ⟨C,d,hc'⟩ := hc m hm cube_metric (1/(2*(m:ℝ))) (by positivity)
  obtain ⟨h,hp,he,hu⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop (2*m*C)).and (fits_rank C ((2^m)^2) d))).exists
  have hb (i) : slotsFor h z i ≤ h*(2^m)^2 :=
    Nat.mul_le_mul_left h (Nat.le_of_lt_succ (z.val i).isLt)
  obtain ⟨r,v,hr,ht,hv,hl⟩ := hc' _ _ hb
  obtain ⟨s,hs,w,hw,hi⟩ := integral v hv
  let x : Raw z := ⟨h,s,r,w⟩
  have hg : Good z x := by
    refine ⟨hm,hp,hs,hr,ht.trans hu,?_,hi⟩
    intro a
    apply (test_size hm _ _).mpr
    change 2*norm2 (w a).1 ≤ _
    rw [hw a]
    exact (hl a).trans (fits_energy z hm he)
  exact ⟨_,File.accepts (fields z) (Good z) (item z) x hg⟩

#print axioms succeeds
end
end Rectangles.Grid.Binary.CubeCode
