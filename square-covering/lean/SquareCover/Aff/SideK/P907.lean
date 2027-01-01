import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2630 : run (boxR T) 60 262144 524288 262144 524288 344064 352256 0x8270824209e03824cb0c84c380ee08421c0827813084ec30e0c380e4209c090c380e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2631 : run (boxR T) 60 786432 524288 262144 524288 344064 352256 0x320c13b080380e7082420c9ee03830ec0e03930c841e0bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
