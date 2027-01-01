import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2236 : run (boxR T) 60 786432 262144 262144 262144 98304 106496 0x32090c3830e7082430e0c39e040701e01c079c101c80270209e7b030e0c39c2090c38301e781027004e4209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2237 : run (boxR T) 60 655360 786432 131072 262144 98304 106496 0x409c9009327041e030e41c1308241e0c079080e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
