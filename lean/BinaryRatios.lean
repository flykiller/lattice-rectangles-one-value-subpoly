import BinaryCharges

namespace Rectangles.Grid.Binary
open Filter Real
open scoped Topology
noncomputable section

def Rate (f : ℕ → ℕ) (u : ℝ) :=
  Tendsto (fun n => (f n:ℝ) / scaleU n) atTop (𝓝 u)

namespace Rate
variable {f g : ℕ → ℕ} {u v : ℝ}

lemma plus (hf : Rate f u) (hg : Rate g v) :
    Rate (fun n => f n+g n) (u+v) := by
  unfold Rate at *
  simp only [Nat.cast_add,add_div]
  exact hf.add hg

lemma times (hf : Rate f u) (k : ℕ) : Rate (fun n => k*f n) (k*u) := by
  unfold Rate at *
  simp only [Nat.cast_mul,mul_div_assoc]
  exact hf.const_mul _

lemma fixed (k : ℕ) : Rate (fun _ => k) 0 :=
  tendsto_const_nhds.div_atTop scale_top

lemma polynomial (p : ℕ) : Rate (fun n => clock n ^ p) 0 := by
  unfold Rate
  simpa only [Nat.cast_pow] using plain_small p

lemma tick : Rate clock 0 := by
  simpa only [pow_one] using! plain_small 1

lemma fees (hf : Rate f 0) (p : ℕ) : Rate (fun n => fee p (clock n) (f n)) 0 := by
  simpa only [mul_zero,add_zero] using! ((((fixed 1).plus (polynomial p)).plus hf).times p)

end Rate

variable {s : Attempt}

theorem leading_cost (ha : Complete s) (H : ℝ) (p : ℕ) :
    Rate (totalBits p s H) (9*√6/2) := by
  have hl : Rate (localBits s) 0 := local_limit ha
  have hb : Rate (fun n => 2*localBits s n) 0 := by simpa using hl.times 2
  have ht : Rate (treeBits s H) (9*√6/2) := leading_limit ha H
  have hc : Rate (copyBits s) 0 := copy_limit ha
  have hr : Rate (rowBits s) 0 := row_limit ha
  have ho : Rate (outerBits s) 0 := outer_limit ha
  have hn : Rate (nodeBits s) 0 := node_limit ha
  have hm := ((hb.fees p).plus ((hl.times 3).plus (Rate.fixed 2))).plus (ht.plus hc)
  have he := (((hm.plus (hn.plus Rate.tick)).plus ho).plus (hr.fees p)).plus (Rate.fixed 2)
  simpa only [zero_add,add_zero,mul_zero] using! he

#print axioms leading_cost
end
end Rectangles.Grid.Binary
