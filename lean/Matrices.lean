import FieldImports

namespace Rectangles.Grid.Fast
open Finset
noncomputable section

abbrev Mat (I J : Type) := I → J → ℚ

variable {I J K : Type}

def ordinary [Fintype J] (a : Mat I J) (b : Mat J K) : Mat I K :=
  fun i k => ∑ j, a i j * b j k

end
end Rectangles.Grid.Fast
