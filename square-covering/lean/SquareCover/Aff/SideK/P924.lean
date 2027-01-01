import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2671 : run (boxR T) 60 131072 786432 131072 262144 393216 401408 0x10c078301e701c0780701e41087084e04c9e04209c13810724107041e0c39c101c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2672 : run (boxR T) 60 393216 786432 131072 262144 393216 401408 0x21038270321e03830e40e039c30209e021c082790c09383084e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
