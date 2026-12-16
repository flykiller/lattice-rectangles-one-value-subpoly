import Blocks

/- A circuit for an arbitrary rectangular shape. Blocks can be stacked
   at different depths and indices can be packed in different orders. -/
namespace Rectangles.Grid.Fast
open Finset
noncomputable section

def zeros {I J U V : Type} (r : I ↪ U) (s : J ↪ V) (x : Mat I J) : Mat U V :=
  Function.extend r (fun i => Function.extend s (x i) (fun _ => 0)) (fun _ _ => 0)

lemma zeros_at {I J U V : Type} (r : I ↪ U) (s : J ↪ V) (x : Mat I J) (i : I) (j : J) :
    zeros r s x (r i) (s j) = x i j := by
  rw [zeros,r.injective.extend_apply,s.injective.extend_apply]

lemma zeros_mul {I J K U V W : Type} [Fintype J] [Fintype V]
    (r : I ↪ U) (s : J ↪ V) (c : K ↪ W) (x : Mat I J) (y : Mat J K) (i : I) (k : K) :
    ordinary (zeros r s x) (zeros s c y) (r i) (c k) = ordinary x y i k := by
  symm
  apply Fintype.sum_of_injective s s.injective
  · intro j hj
    rw [zeros,r.injective.extend_apply,Function.extend_apply' _ _ _ hj,zero_mul]
  · intro j
    rw [zeros_at,zeros_at]

inductive Circuit : (I J K : Type) → [Fintype J] → Type 1 where
  | plain (I J K : Type) [Fintype J] : Circuit I J K
  | rename {I J K U V W : Type} [Fintype J] [Fintype V]
      (rows : I ≃ U) (middle : J ≃ V) (cols : K ≃ W)
      (next : Circuit U V W) : Circuit I J K
  | pad {I J K U V W : Type} [Fintype J] [Fintype V]
      (rows : I ↪ U) (middle : J ↪ V) (cols : K ↪ W)
      (next : Circuit U V W) : Circuit I J K
  | useBlock (c : Certificate) {U V W : Type} [Fintype V]
      (next : Circuit U V W) : Circuit (c.I × U) (c.J × V) (c.K × W)

namespace Circuit
variable {I J K : Type} [Fintype J]

def run {I J K : Type} [Fintype J] : Circuit I J K → Mat I J → Mat J K → Mat I K
  | @Circuit.plain _ _ _ _ => ordinary
  | @Circuit.rename _ _ _ _ _ _ _ _ r m c next => fun x y i k =>
      next.run (fun u v => x (r.symm u) (m.symm v))
        (fun v w => y (m.symm v) (c.symm w)) (r i) (c k)
  | @Circuit.pad _ _ _ _ _ _ _ _ r m c next => fun x y i k =>
      next.run (zeros r m x) (zeros m c y) (r i) (c k)
  | @Circuit.useBlock cert _ _ _ _ next => cert.evaluate next.run

theorem run_ok (p : Circuit I J K) :
    p.run = ordinary := by
  induction p with
  | plain => rfl
  | rename r m c next ih =>
    funext x y i k
    simp only [run,ih,ordinary,Equiv.symm_apply_apply]
    exact m.symm.sum_comp (fun j => x i j * y j k)
  | pad r m c next ih =>
    funext x y i k
    rw [run,ih]
    exact zeros_mul r m c x y i k
  | useBlock cert next ih =>
    funext x y
    exact cert.evaluate_ok next.run ih x y

#print axioms zeros_mul
#print axioms run_ok
end Circuit
end
end Rectangles.Grid.Fast
