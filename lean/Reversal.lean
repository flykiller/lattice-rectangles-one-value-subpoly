import FaceTwin

namespace Rectangles.Grid
open Finset Polynomial
noncomputable section

def turned (N : ℕ) := mix (turnFront N) (turnBack N) turnKernel (start N)

theorem exchange (N : ℕ) (x y : List ℕ) :
    turned N x y = (-1:ℚ[X])^(height energy x+height energy y) • four N y x := by
  let c (i : ℕ) := (-1:ℚ[X])^energy i
  have hf : turnFront N = fun i => c i • back N i := by
    funext i
    rw [turnFront,back,smul_smul]
    simp only [c,← mul_pow,neg_one_mul,neg_sub]
  have hb : turnBack N = fun i => c i • front N i := by
    funext i
    rw [turnBack,front,smul_smul]
    simp only [c,← mul_pow,neg_one_mul,neg_sub]
  have hk : turnKernel = fun i j => c i*c j*kernel j i := by
    funext i j
    rw [turnKernel,kernel,loss_sym,map_mul,map_pow,map_neg,map_one,pow_add,mul_assoc]
  rw [turned,hf,hb,hk]
  have hh := mix_scale (back N) (front N) (fun j i => kernel i j) (start N) c c x y
  unfold c at *
  rw [hh,factor_height,factor_height,← pow_add,four,mix_swap _ _ _ _ face_comm]

theorem four_twin (N : ℕ) (x y : List ℕ) :
    Symmetry (height energy x + height energy y) (four N x y) (turned N x y) := by
  unfold four turned
  induction x generalizing y with
  | nil =>
    rw [height_nil,zero_add,mix,mix]
    induction y with
    | nil => exact start_twin _
    | cons j y ih => rw [height_cons,chain,chain]; exact back_twin ih j
  | cons i x ih =>
    rw [mix,mix,height_cons,add_assoc]
    intro t s
    simp only [Pi.add_apply,pluck_apply,Pi.smul_apply,smul_eq_mul]
    apply Twin.add (front_twin (ih y) i t s)
    apply Twin.pick
    intro j v _ hp
    have hh := (kernel_twin i j).mul (ih v t s)
    have he := height_perm energy hp
    rw [height_cons] at he
    rw [show energy i + energy j + (height energy x + height energy v +
          mass size t + mass size s) = energy i + (height energy x + height energy y) +
          mass size t + mass size s by omega] at hh
    exact hh

variable {N : ℕ}
def budget (x y : List ℕ) (t s : Bag (Fin N)) :=
  height energy x + height energy y + mass size t + mass size s

theorem four_degree (x y : List ℕ) (t s : Bag (Fin N)) :
    (four N x y t s).natDegree ≤ budget x y t s := (four_twin N x y t s).degree

theorem four_reflect (x y : List ℕ) (t s : Bag (Fin N)) {j : ℕ}
    (hj : j ≤ budget x y t s) :
    (four N x y t s).coeff j =
    (-1:ℚ)^(height energy x+height energy y) * (four N y x t s).coeff (budget x y t s-j) := by
  have hh := (four_twin N x y t s).coeff (Nat.sub_le (budget x y t s) j)
  change _ = (four N x y t s).coeff (budget x y t s-(budget x y t s-j)) at hh
  rw [Nat.sub_sub_self hj,exchange,Pi.smul_apply,Pi.smul_apply,smul_eq_mul] at hh
  rw [← hh,← coeff_C_mul]
  simp

#print axioms four_degree
#print axioms four_reflect
end
end Rectangles.Grid
