import ParkPham.Master
import ParkPham.Main

/-!
# Main results with Bell's Proposition 4 as the only hypothesis
-/

namespace ParkPham

theorem bellMaster : BellMaster := masterInequality_of_bell

theorem bellA1 : BellA1 := fun hP => mainA1 (masterInequality_of_bell hP)

theorem bellA2 : BellA2 := fun hP => mainA2 (masterInequality_of_bell hP)

theorem bellL2 : BellL2 := fun hP => mainL2 (masterInequality_of_bell hP)

theorem bellPiecewise : BellPiecewise := fun hP => mainPiecewise (masterInequality_of_bell hP)

end ParkPham
