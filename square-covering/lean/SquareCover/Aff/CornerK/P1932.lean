import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5108 : run (boxR T) 60 720896 2031616 65536 65536 393216 397312 0xe0c390380e7032430e0c9e0c38241c20908279041c0e10781070e70209c381070e4209087041e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5109 : run (boxR T) 60 720896 2031616 65536 65536 397312 401408 0x70e02409c1080e79041c107813080e421e70c10781070e4027041e083240e0c9c08279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
