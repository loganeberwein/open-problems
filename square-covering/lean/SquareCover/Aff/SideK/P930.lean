import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2686 : run (boxR T) 60 786432 1572864 262144 524288 401408 409600 0x13203b01c20c903830e780902703830e40e0c39ee0c3830ec09027038070e40e0c39e02409c0e0c3903830e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2687 : run (boxR T) 60 1572864 1572864 524288 524288 401408 409600 0xb08e0072c20bb03830ec30e0c3b8230c38ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
