import DigitTest
import Mathlib.Data.Fintype.BigOperators

/- Sum out each position digit, retaining only the two-bit boundary states. -/
namespace Rectangles.Compact.Carry
open Finset Rectangles.Subpower

lemma split_sum {H : ℕ} (hh : 0 < H) (K : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ range (K*H), f x =
      ∑ b ∈ range H, ∑ z ∈ range K, f (b+z*H) := by
  rw [← sum_product' (range H) (range K)]
  let i := fun x : ℕ => (x%H,x/H)
  apply sum_bij (fun x _ => i x)
  · intro x hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hh),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hh).mpr (mem_range.mp hx))⟩
  · intro x _ y _ he
    have e1 : x%H = y%H := congrArg Prod.fst he
    have e2 : x/H = y/H := congrArg Prod.snd he
    rw [← Nat.mod_add_div x H,e1,e2,Nat.mod_add_div]
  · rintro ⟨b,z⟩ hp
    obtain ⟨hb,hz⟩ := mem_product.mp hp
    have hb' : b<H := mem_range.mp hb
    have hz' : z<K := mem_range.mp hz
    refine ⟨b+z*H, mem_range.mpr ?_, ?_⟩
    · have h := Nat.mul_le_mul_right H (show z+1 ≤ K from hz')
      rw [Nat.succ_mul] at h
      omega
    · simp [i,Nat.add_mul_div_right _ _ hh,Nat.div_eq_of_lt hb',Nat.mod_eq_of_lt hb']
  · intro x _
    dsimp [i]
    rw [Nat.mul_comm (x/H),Nat.mod_add_div]

def transfer (H : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,v => if v=0 then 1 else 0
  | k+1,N,a,c,v =>
    ∑ w ∈ range 4, ways H (N%H) (a%H+c%H+v) w *
      transfer H k (N/H) (a/H) (c/H) w

theorem transfer_correct {H : ℕ} (hh : 0 < H) (k N a c v : ℕ) (hv : v<4) :
    transfer H k N a c v =
      ∑ x ∈ range (H^k), if run H k N a c x v = 0 then 1 else 0 := by
  induction k generalizing N a c v with
  | zero => by_cases hv' : v=0 <;> simp [run,transfer,hv']
  | succ k ih =>
    let f (w : ℕ) := transfer H k (N/H) (a/H) (c/H) w
    let g (b : ℕ) := borrow H (N%H) (a%H+c%H+v+b)
    have hg (b : ℕ) (hb : b ∈ range H) : g b ∈ range 4 := by
      unfold g
      rw [Nat.add_right_comm _ v,mem_range]
      exact two_bits (Nat.mod_lt _ hh) (Nat.mod_lt _ hh) (Nat.mod_lt _ hh) (mem_range.mp hb) hv
    rw [transfer,pow_succ,split_sum hh]
    calc
      _ = ∑ w ∈ range 4, ∑ _b ∈ (range H).filter (fun b => g b = w), f w := by
        apply sum_congr rfl
        intro w _
        rw [sum_const,nsmul_eq_mul,← ways_correct _ _ _ _ (Nat.mod_lt _ hh)]
        rfl
      _ = ∑ b ∈ range H, f (g b) := sum_fiberwise_of_maps_to' hg f
      _ = _ := by
        apply sum_congr rfl
        intro b hb
        have hbl := mem_range.mp hb
        dsimp only [f]
        rw [ih _ _ _ _ (mem_range.mp (hg b hb))]
        apply sum_congr rfl
        intro z _
        rw [run,Nat.add_mul_div_right _ _ hh,Nat.div_eq_of_lt hbl,zero_add]
        simp only [step,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hbl,g,
          Nat.add_right_comm (a%H+c%H) v b]

lemma fin_range (N : ℕ) (f : ℕ → ℕ) :
    ∑ x : Fin N, f x.val = ∑ x ∈ range N, f x := by
  exact sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr x.isLt)
    (fun _ _ _ _ he => Fin.ext he) (fun x hx => ⟨⟨x,mem_range.mp hx⟩,mem_univ _,rfl⟩)
    (fun _ _ => rfl)

theorem position_sum (r b n a c : ℕ) :
    transfer (2^b) (r*r) (n-1) a c 0 =
      ∑ x : Word (r*(r*b)), if run (2^b) (r*r) (n-1) a c x.val 0 = 0 then 1 else 0 := by
  rw [transfer_correct (by positivity) _ _ _ _ _ (by decide),digit_span]
  exact (fin_range _ (fun x => if run (2^b) (r*r) (n-1) a c x 0 = 0 then 1 else 0)).symm

#print axioms transfer_correct
#print axioms position_sum
end Rectangles.Compact.Carry
