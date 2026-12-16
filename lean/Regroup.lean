import Network

namespace Rectangles.Compact.Network
open Finset Rectangles.Subpower
noncomputable section

abbrev Band (w : ℕ) := (Word w × Word w) × (Word w × Word w)
variable {r b : ℕ}

def bundle (s : Wires r b) (u : Fin r) (j : Fin (2*r+1)) : Band (width r b) :=
  ((s.1.1 u j,s.1.2 u j),(s.2.1 u j,s.2.2 u j))

end
end Rectangles.Compact.Network
