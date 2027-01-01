import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5177 : run (boxR T) 60 589824 1900544 65536 65536 401408 409600 0x2090832703830e420c39e0c380270e410701e02409c10879c32090c807279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5178 : run (boxR T) 60 589824 2031616 65536 65536 401408 409600 0x2039080e70c3830e40e0c39e0c38130e430e0c39c30e0c90c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
