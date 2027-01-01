import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2654 : run (boxR T) 60 1310720 1572864 262144 524288 368640 376832 0xe007b024209c1087820c90383270c84321ee0c108278108708241ec0e0c3903830e70c84321e03832420c9c3210c87bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2655 : run (boxR T) 60 1835008 1572864 262144 524288 368640 376832 0x20c3b030ee081304ec30e0c07bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2656 : run (boxR T) 60 262144 262144 262144 262144 376832 385024 0x320c9303830e4e041c0380e7b0c3830e40e039c3210c3830e7830e090c3830e7080e41ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
