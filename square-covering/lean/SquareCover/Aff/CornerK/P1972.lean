import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5209 : run (boxR T) 60 1245184 393216 65536 131072 409600 417792 0x10c3832704209e082430e09c0908790c3830e421c30e0c9080e7830e0c3908270c8430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5210 : run (boxR T) 60 1441792 131072 131072 131072 409600 417792 0x1304e0c39082704c13830e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5211 : run (boxR T) 60 1376256 327680 65536 65536 409600 417792 0x30e0c3908270c3830e421e08241c0e0c39079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
