import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1950 : run (boxR T) 60 1114112 131072 65536 131072 65536 73728 0xc9304e0c3830e4c0c907903241c0c380e7830e0c3908708070e430e04c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1951 : run (boxR T) 60 1245184 131072 65536 131072 65536 73728 0x30e0c3930c83041e4e0380e4c30e0c39390c3830e4c070e0c0793830e0c3930c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1952 : run (boxR T) 60 1179648 393216 131072 131072 65536 73728 0x304c84e04c13901c0c878072704c138209303241e4070e039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
