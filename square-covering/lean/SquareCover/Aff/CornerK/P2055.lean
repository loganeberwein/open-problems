import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5425 : run (boxR T) 60 720896 65536 65536 65536 434176 438272 0x301e01c90c108278107024209e70380e421080e7041e04209c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5426 : run (boxR T) 60 720896 65536 65536 65536 438272 442368 0x30e0c390c107830241e7021c07830e42093041e082409c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5427 : run (boxR T) 60 720896 196608 65536 65536 434176 442368 0x10c87041e01c079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5428 : run (boxR T) 60 655360 393216 131072 131072 434176 442368 0x30e0c390c3830e70c3830e407041e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
