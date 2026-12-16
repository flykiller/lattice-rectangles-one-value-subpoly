import FastStrip

/- The array holds the integers lo+1 through hi. Traversing multiples
   backwards allows a structural recursion on their quotients. -/
namespace Rectangles.Fast

def marks (lo p : ℕ) : ℕ → Array Residue → Array Residue
  | 0, a => a
  | j+1, a =>
    let d := p*(j+1)
    if lo < d then marks lo p j (a.modify (d-(lo+1)) (strip p)) else a

theorem marks_size (lo p j : ℕ) (a : Array Residue) : (marks lo p j a).size = a.size := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [marks]
    split <;> simp only [ih,Array.size_modify]

theorem marks_at {lo p d : ℕ} (j : ℕ) (hp : 0 < p) (hd : lo < d) (a : Array Residue) :
    (marks lo p j a)[d-(lo+1)]? =
      if p ∣ d ∧ d ≤ p*j then (a[d-(lo+1)]?).map (strip p) else a[d-(lo+1)]? := by
  induction j generalizing a with
  | zero => simp [marks,show d ≠ 0 by omega]
  | succ j ih =>
    rw [marks]
    by_cases h : lo < p*(j+1)
    · rw [ite_eq_left h,ih,Array.getElem?_modify]
      by_cases he : d = p*(j+1)
      · have hb : ¬d ≤ p*j := by rw [he,mul_add,mul_one]; omega
        have hv : p ∣ d := by rw [he]; exact dvd_mul_right _ _
        simp [hb,hv,← he]
      · have hn : p*(j+1)-(lo+1) ≠ d-(lo+1) := by omega
        have hc : (p ∣ d ∧ d ≤ p*(j+1)) ↔ p ∣ d ∧ d ≤ p*j := by
          refine ⟨?_,fun u => ⟨u.1,u.2.trans (Nat.mul_le_mul_left p (Nat.le_succ j))⟩⟩
          rintro ⟨hv,ht⟩
          refine ⟨hv,?_⟩
          obtain ⟨x,hx⟩ := hv
          rw [hx] at ht he ⊢
          have := Nat.le_of_mul_le_mul_left ht hp
          have hn' : x ≠ j+1 := fun u => he (congrArg (p * ·) u)
          exact Nat.mul_le_mul_left p (by omega)
        simp only [ite_eq_right hn,hc]
    · have ht : ¬d ≤ p*(j+1) := by omega
      simp only [ite_eq_right h,ht,and_false,ite_false]

theorem visit {lo hi p d : ℕ} (hp : 0 < p) (hdl : lo < d) (hdh : d ≤ hi)
    (a : Array Residue) :
    (marks lo p (hi/p) a)[d-(lo+1)]? =
      if p ∣ d then (a[d-(lo+1)]?).map (strip p) else a[d-(lo+1)]? := by
  rw [marks_at _ hp hdl]
  by_cases hv : p ∣ d
  · have hc : d ≤ p*(hi/p) := by
      calc
        d = p*(d/p) := (Nat.mul_div_cancel' hv).symm
        _ ≤ _ := Nat.mul_le_mul_left p (Nat.div_le_div_right hdh)
    simp [hc,hv]
  · simp [hv]

#print axioms visit
end Rectangles.Fast
