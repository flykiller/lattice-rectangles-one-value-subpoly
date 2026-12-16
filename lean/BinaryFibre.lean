import CubeEnergy
import BinaryOrder

/- Projection to an arbitrary subset of axes. We work directly with the
   endpoints of each Boolean wire, including parallel copies. -/
namespace Rectangles.Grid.Cube.Drawing
open Finset Binary Fibers
open scoped Classical
noncomputable section
variable {n m : ℕ} {g : BitGraph n} (d : Drawing g m)

def fibre (s : Finset (Fin m)) (x : Point m) :=
  univ.filter (fun v => ∀ j ∈ s, d.pos v j = x j)

lemma mem_fibre (s : Finset (Fin m)) (x : Point m) (v : Fin n) :
    v ∈ d.fibre s x ↔ ∀ j ∈ s, d.pos v j = x j := by simp [fibre]

lemma all_fibre (x : Point m) : d.fibre univ x = {d.pos.symm x} := by
  ext v
  rw [mem_fibre,mem_singleton,← d.pos.apply_eq_iff_eq,d.pos.apply_symm_apply]
  simp [funext_iff]

lemma root_fibre (x : Point m) : d.fibre ∅ x = univ := by ext; simp [mem_fibre]

def arm (s : Finset (Fin m)) (i : Fin m) (x : Point m) (b : Bool) :=
  d.fibre s (Function.update x i b)

variable {s : Finset (Fin m)} {i : Fin m}

lemma mem_arm (hi : i ∈ s) (x : Point m) (b : Bool) (v : Fin n) :
    v ∈ d.arm s i x b ↔ v ∈ d.fibre (s.erase i) x ∧ d.pos v i = b := by
  rw [arm,mem_fibre,mem_fibre]
  constructor
  · intro h
    refine ⟨fun j hj => ?_,by simpa using h i hi⟩
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    simpa [hn] using h j hj
  · rintro ⟨h,hb⟩ j hj
    by_cases he : j=i
    · simpa [he] using hb
    simpa [he] using h j (mem_erase.mpr ⟨he,hj⟩)

theorem split_fibre (hi : i ∈ s) (x : Point m) :
    Disjoint (d.arm s i x false) (d.arm s i x true) ∧
    d.arm s i x false ∪ d.arm s i x true = d.fibre (s.erase i) x := by
  constructor
  · apply disjoint_left.mpr
    intro v h₀ h₁
    exact Bool.false_ne_true (((d.mem_arm hi x false v).mp h₀).2.symm.trans
      ((d.mem_arm hi x true v).mp h₁).2)
  · ext v
    rw [mem_union,d.mem_arm hi,d.mem_arm hi]
    cases d.pos v i <;> simp

lemma endpoints (s : Finset (Fin m)) (x : Point m) (e : g.E) (hi : d.axis e ∉ s) :
    g.src e ∈ d.fibre s x ↔ g.dst e ∈ d.fibre s x := by
  have he (j) (hj : j ∈ s) : d.pos (g.src e) j = d.pos (g.dst e) j := by
    by_contra h
    exact hi ((d.diff e j).mp h ▸ hj)
  rw [mem_fibre,mem_fibre]
  exact ⟨fun h j hj => (he j hj).symm.trans (h j hj),
         fun h j hj => (he j hj).trans (h j hj)⟩

lemma exposed (s : Finset (Fin m)) (x : Point m) (e : g.E) :
    g.border (d.fibre s x) e ↔ d.axis e ∈ s ∧ g.src e ∈ d.fibre (s.erase (d.axis e)) x := by
  by_cases hi : d.axis e ∈ s
  · let i := d.axis e
    have hu : d.arm s i x (x i) = d.fibre s x := by simp [arm]
    have hn := d.endpoints (s.erase i) x e (notMem_erase i s)
    have hd := (d.diff e i).mpr rfl
    have hb : (d.pos (g.src e) i = x i ∨ d.pos (g.dst e) i = x i) := by
      cases h₀ : d.pos (g.src e) i <;> cases h₁ : d.pos (g.dst e) i <;>
        cases x i <;> simp [h₀,h₁] at hd ⊢
    rw [← hu,BitGraph.border,BitGraph.inside,d.mem_arm hi,d.mem_arm hi,← hn]
    change _ ↔ i ∈ s ∧ _
    have hd' : ¬ (d.pos (g.src e) i = x i ∧ d.pos (g.dst e) i = x i) :=
      fun h => hd (h.1.trans h.2.symm)
    change i ∈ s at hi
    tauto
  · simp [BitGraph.border,BitGraph.inside,d.endpoints s x e hi,hi]

lemma common_dir (hi : i ∈ s) (x : Point m) (b : Bool) (e : g.E) :
    g.common (d.arm s i x b) (d.arm s i x (!b)) e ↔
      g.border (d.arm s i x b) e ∧ d.axis e=i := by
  constructor
  · intro h
    have hh := h.1
    refine ⟨hh,?_⟩
    apply ((d.diff e i).mp ?_).symm
    intro he
    have ha := h.1.1
    have hb := h.2.1
    rw [d.mem_arm hi,d.mem_arm hi,he] at ha hb
    cases b <;> cases hq : d.pos (g.dst e) i <;> simp [hq] at ha hb
  · rintro ⟨h,hj⟩
    refine ⟨h,?_⟩
    rw [arm,d.exposed,hj] at h ⊢
    refine ⟨hi,?_⟩
    rw [mem_fibre] at h ⊢
    intro j hjs
    simpa [Function.update_of_ne (mem_erase.mp hjs).1] using h.2 j hjs

#print axioms split_fibre
#print axioms exposed
#print axioms common_dir
end
end Rectangles.Grid.Cube.Drawing
