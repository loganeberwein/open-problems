import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5409 : run (boxR T) 60 65536 65536 65536 65536 434176 442368 0x130e041c0790c381304e70c830e420c39e0c07830e413041e01c0279c070e0c1027902409c107810827024209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5410 : run (boxR T) 60 65536 196608 65536 65536 434176 442368 0x2090c830e708240e039e08240e09c30e0c10790c383041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
