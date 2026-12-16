import LastColumn

namespace Rectangles.Grid.Fold
open Finset Rectangles.Compact Rectangles.Compact.Boundary Rectangles.Compact.Network
open scoped Classical
noncomputable section

variable {r b : ℕ} (n : ℕ) (x : History (r*r))

def factor (t : Towers r b) (i : Fin r) : ℚ :=
  (rowAt (b:=b) n x i (fun j => t j i):ℚ) *
  ∏ s : Fin 2, (checkAt (b:=b) (regular i s) (t (regular i s)):ℚ)

theorem by_columns (t : Towers r b) :
    (rawBoard r b n x).eval ((towers r b).symm t) =
    (checkAt (b:=b) (Fin.last (2*r)) (t (Fin.last (2*r))):ℚ) *
      ∏ i : Fin r, factor n x t i := by
  let a := (towers r b).symm t
  change (∏ v, localValue n b x v (look v a)) = _
  rw [Fintype.prod_sum_type]
  change (∏ i : Fin r, (rowAt (b:=b) n x i (fun j => t j i):ℚ)) *
    (∏ j, (checkAt (b:=b) j (towers r b a j):ℚ)) = _
  rw [show towers r b a = t from (towers r b).apply_symm_apply _,col_prod]
  simp only [factor,prod_mul_distrib]
  ring

def around (i : Fin r) (o p : Outer r b) :=
  ∀ e : Off r, i=e.val.1 ∨ i=e.val.2 → o e = p e

theorem factor_ext (z : Last r b) {o p : Outer r b} (d f : Fin r → Inner r b)
    (i : Fin r) (ho : around i o p) (hd : d i = f i) :
    factor n x (assemble z o d) i = factor n x (assemble z p f) i := by
  have hr : (fun j => assemble z o d j i) = (fun j => assemble z p f j i) := by
    funext j
    obtain ⟨c,rfl⟩ := (col r).surjective j
    cases c with
    | none => exact congrFun ((last z o d).trans (last z p f).symm) i
    | some a =>
      rcases a with ⟨j,s⟩
      change assemble z o d (regular j s) i = assemble z p f (regular j s) i
      rw [entry,entry,item,item]
      split
      · rw [hd]
      next h => rw [ho ⟨(i,j),h⟩ (Or.inl rfl)]
  have hc (s : Fin 2) : assemble z o d (regular i s) = assemble z p f (regular i s) := by
    funext j
    rw [entry,entry,item,item]
    split
    next h => subst j; rw [hd]
    next h => rw [ho ⟨(j,i),h⟩ (Or.inr rfl)]
  simp only [factor,hr,hc]

def vertex (z : Last r b) (o : Outer r b) (i : Fin r) : ℚ :=
  ∑ e : Inner r b, factor n x (assemble z o (fun _ => e)) i

theorem vertex_ext (z : Last r b) {o p : Outer r b} (i : Fin r) (h : around i o p) :
    vertex n x z o i = vertex n x z p i := by
  exact sum_congr rfl fun _ _ => factor_ext n x z _ _ i h rfl

theorem raw_fold (b : ℕ) :
    (rawBoard r b n x).value =
    ∑ z : Last r b, (checkAt (b:=b) (Fin.last (2*r)) z:ℚ) *
      ∑ o : Outer r b, ∏ i, vertex n x z o i := by
  refine Eq.trans ((towers r b).symm.sum_comp (fun a : Wires r b =>
    (rawBoard r b n x).eval a)).symm ?_
  simp only [by_columns]
  rw [← (boxes r b).sum_comp (fun t : Towers r b =>
      (checkAt (b:=b) (Fin.last (2*r)) (t (Fin.last (2*r))):ℚ) *
      ∏ i, factor n x t i),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro o _
  change (∑ d, (checkAt (b:=b) (Fin.last (2*r)) (assemble z o d (Fin.last (2*r))):ℚ) *
    ∏ i, factor n x (assemble z o d) i) = _
  simp only [last,vertex,Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro d _
  congr 1
  apply prod_congr rfl
  intro i _
  exact factor_ext n x z _ _ i (fun _ _ => rfl) rfl

#print axioms vertex_ext
#print axioms raw_fold
end
end Rectangles.Grid.Fold
