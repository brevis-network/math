import BinaryPT.BitOrder
import BinaryPT.BitRipple
import BinaryPT.SemanticsEq

/-! Stack-machine implementations of binary addition, truncated
subtraction, and the two order tests on arbitrary tree arguments. -/

namespace BinaryPT.StackVM.Implements

theorem add : Implements (.op .add) := ripple_add.implements

theorem sub : Implements (.op .sub) := ripple_sub.implements

theorem le : Implements (.op .le) := le_of_sub_eq sub eq

theorem lt : Implements (.op .lt) := lt_of_le le

end BinaryPT.StackVM.Implements
