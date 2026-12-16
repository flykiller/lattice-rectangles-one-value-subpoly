import FixedRows

namespace Rectangles.Compact.Boundary
open Finset Rectangles.Subpower Network
noncomputable section

variable {r b : ℕ}

def testsHere (j : Fin (2*r+1)) (v : Line r (width r b)) : Prop :=
  let a := ∑ u, (v u).1.1.val * (2^b)^u.val
  let z := ∑ u, (v u).1.2.val * (2^b)^u.val
  let c := ∑ u, (v u).2.1.val * (2^b)^u.val
  let d := ∑ u, (v u).2.2.val * (2^b)^u.val
  a * c ≡ z * d [MOD 2^(r*b)-(j.val+1)]

end
end Rectangles.Compact.Boundary
