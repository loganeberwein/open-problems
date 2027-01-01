import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5053 : run (boxR T) 60 65536 917504 65536 131072 393216 401408 0x1080e70240e0c39e040e0c39c2090c3832790c3830e43209c32107830e01c902704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5054 : run (boxR T) 60 196608 917504 65536 131072 393216 401408 0x304e0c1390039c0390c0780701e781007801e703830e40704e04209c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
