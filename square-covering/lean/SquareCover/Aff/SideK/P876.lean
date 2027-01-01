import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2541 : run (boxR T) 60 262144 1310720 262144 262144 196608 204800 0x30e030e0c100e79c00c9c38087278084c08780272701e4200e0939c32090c38324c3830e7b01c3810c82704ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2542 : run (boxR T) 60 262144 1835008 262144 262144 196608 204800 0x70e04c3b0c830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2543 : run (boxR T) 60 786432 1310720 262144 262144 196608 204800 0x209038301e7007209e030e0c9c07b0209c380e0c3930c0380e78303243030e4e03830e4c30e0c939e401079ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
