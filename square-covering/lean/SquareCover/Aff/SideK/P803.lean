import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2324 : run (boxR T) 60 2031616 1966080 65536 131072 106496 114688 0x704041e1e0901304e4c04c139078030e700c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2325 : run (boxR T) 60 262144 262144 262144 262144 114688 122880 0x82701e0b08241c2093830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2326 : run (boxR T) 60 262144 786432 262144 262144 114688 122880 0x2090832701e04c093b01c01e0079010827804209e781070409c2090780870824209e43204c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
