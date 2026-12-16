import FastMarks

namespace Rectangles.Fast
open ArithmeticFunction

def window (lo hi : ℕ) :=
  Array.ofFn (fun k : Fin (hi-lo) => seed (lo+1+k.val))

def scan (lo hi : ℕ) : ℕ → Array Residue
  | 0 => window lo hi
  | j+1 => marks lo (j+2) (hi/(j+2)) (scan lo hi j)

def sieve (lo hi : ℕ) := scan lo hi (hi.sqrt-1)

def read (lo d : ℕ) (a : Array Residue) : ℤ :=
  finish (a[d-(lo+1)]?.getD default)

theorem scan_size (lo hi j : ℕ) : (scan lo hi j).size = hi-lo := by
  induction j with
  | zero => simp [scan,window]
  | succ j ih => rw [scan,marks_size,ih]

theorem sieve_size (lo hi : ℕ) : (sieve lo hi).size = hi-lo :=
  scan_size lo hi _

theorem scan_clean {lo hi d : ℕ} (hdl : lo < d) (hdh : d ≤ hi) (j : ℕ) :
    ∃ s, (scan lo hi j)[d-(lo+1)]? = some s ∧ Clean d (j+1) s := by
  induction j with
  | zero =>
    refine ⟨seed d,?_,start_clean (by omega)⟩
    rw [scan,window,Array.getElem?_ofFn,dite_eq_left (by omega)]
    simp only [Nat.add_sub_of_le (show lo+1 ≤ d from hdl)]
  | succ j ih =>
    obtain ⟨s,hs,h⟩ := ih
    rw [scan,visit (by omega) hdl hdh,hs]
    by_cases hv : j+2 ∣ d
    · exact ⟨strip (j+2) s,by simp [hv],h.next rfl (by omega)⟩
    · exact ⟨s,by simp [hv],h.skip rfl hv⟩

theorem sieve_read {lo hi d : ℕ} (hdl : lo < d) (hdh : d ≤ hi) :
    read lo d (sieve lo hi) = moebius d := by
  obtain ⟨s,hs,h⟩ := scan_clean hdl hdh (hi.sqrt-1)
  have := Nat.sqrt_le_sqrt hdh
  rw [read,sieve,hs]
  exact h.done (by omega) (by omega)

#print axioms sieve_size
#print axioms sieve_read
end Rectangles.Fast
