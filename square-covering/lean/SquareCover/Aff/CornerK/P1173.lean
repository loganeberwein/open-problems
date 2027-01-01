import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3142 : run (boxR T) 60 917504 1310720 131072 262144 221184 229376 0x30e0390c870c3830e40e039e03830e4c30e0c3903830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3143 : run (boxR T) 60 786432 1835008 262144 262144 221184 229376 0x304e0c13b041c1078107042039ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3144 : run (boxR T) 60 1310720 1572864 262144 524288 221184 229376 0x130e041c1087b01c38108270209ee082409c2090780701ec210827038240e039e04c2093bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
