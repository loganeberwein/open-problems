import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2740 : run (boxR T) 60 262144 1572864 262144 524288 434176 442368 0x20b04c20390278300e4039ee021c820903830e708430e0c39ec300e4039e0321c03900e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2741 : run (boxR T) 60 786432 1572864 262144 524288 434176 442368 0x3201c07b0072e0138c1082704209e02093bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2742 : run (boxR T) 60 1572864 1572864 524288 524288 434176 442368 0xb082e0409c38130ec20c3bb0c20938c130e03b80ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
