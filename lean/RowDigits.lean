import Regroup

/- The interleaved rows of digits are independent Cartesian factors. -/
namespace Rectangles.Compact.Network
open Finset Rectangles.Subpower
noncomputable section

variable {r b : ℕ}

abbrev Line (r b : ℕ) := Fin r → Band b

def digits (r b : ℕ) (z : Word (r*(r*b))) (u i : Fin r) : Word b :=
  ⟨digit (2^b) z.val (i.val*r+u.val),Nat.mod_lt _ (by positivity)⟩

def strips (z : FourWords r b) (u i : Fin r) : Band b :=
  ((digits r b z.1.1 u i,digits r b z.1.2 u i),
   (digits r b z.2.1 u i,digits r b z.2.2 u i))

lemma packet_local (x y : Word (r*(r*b))) (u : Fin r)
    (h : ∀ i, digits r b x u i = digits r b y u i) (j : Fin (2*r+1)) :
    sendWord r b x u j = sendWord r b y u j := by
  apply Fin.ext
  change packet r b x.val u.val (j.val+1) = packet r b y.val u.val (j.val+1)
  apply sum_congr rfl
  intro i hi
  exact congrArg (fun q : Word b => q.val*(j.val+1)^i) (h ⟨i,mem_range.mp hi⟩)

lemma strip_local (x y : FourWords r b) (u : Fin r)
    (h : strips x u = strips y u) (j : Fin (2*r+1)) :
    bundle (send x) u j = bundle (send y) u j := by
  have he (i : Fin r) := congrFun h i
  simp only [strips,Prod.mk.injEq] at he
  exact Prod.ext
    (Prod.ext (packet_local _ _ u (fun i => (he i).1.1) j)
      (packet_local _ _ u (fun i => (he i).1.2) j))
    (Prod.ext (packet_local _ _ u (fun i => (he i).2.1) j)
      (packet_local _ _ u (fun i => (he i).2.2) j))

lemma bundles_eq (x y : Wires r b)
    (h : ∀ u j, bundle x u j = bundle y u j) : x = y := by
  simp only [bundle,Prod.mk.injEq] at h
  exact Prod.ext
    (Prod.ext (funext fun u => funext fun j => (h u j).1.1)
              (funext fun u => funext fun j => (h u j).1.2))
    (Prod.ext (funext fun u => funext fun j => (h u j).2.1)
              (funext fun u => funext fun j => (h u j).2.2))

lemma strips_inj (r b : ℕ) : Function.Injective (@strips r b) := by
  intro x y he
  apply send_injective r b
  exact bundles_eq _ _ (fun u j => strip_local _ _ u (congrFun he u) j)

lemma strips_card (r b : ℕ) :
    Fintype.card (FourWords r b) = Fintype.card (Fin r → Line r b) := by
  simp only [FourWords,Word,Line,Band,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
  simp only [← pow_add,← pow_mul]
  congr 1
  ring

def stripsEquiv (r b : ℕ) : FourWords r b ≃ (Fin r → Line r b) :=
  Equiv.ofBijective strips
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨strips_inj r b,strips_card r b⟩)

def fromLine (d : Line r b) (u : Fin r) (j : Fin (2*r+1)) : Band (width r b) :=
  bundle (send ((stripsEquiv r b).symm (fun _ => d))) u j

theorem fromLine_eq (z : FourWords r b) (u : Fin r) (j : Fin (2*r+1)) :
    fromLine (strips z u) u j = bundle (send z) u j := by
  apply strip_local
  exact congrFun ((stripsEquiv r b).apply_symm_apply (fun _ => strips z u)) u

def towers (r b : ℕ) : Wires r b ≃ (Fin (2*r+1) → Line r (width r b)) where
  toFun s j u := bundle s u j
  invFun v := ((fun u j => (v j u).1.1,fun u j => (v j u).1.2),
               (fun u j => (v j u).2.1,fun u j => (v j u).2.2))
  left_inv _ := rfl
  right_inv _ := rfl

#print axioms stripsEquiv
#print axioms fromLine_eq
end
end Rectangles.Compact.Network
