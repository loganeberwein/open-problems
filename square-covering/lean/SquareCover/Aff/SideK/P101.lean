import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p311 : run (boxS T true false) 60 7520256 655360 147456 131072 24576 28672 0x2090209c10c83278082704e70c3830e421321e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p312 : run (boxS T true false) 60 7520256 655360 147456 131072 28672 32768 0xe039c210c38072780380e704320c9e70c0827830209e42090701e0824c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p313 : run (boxS T true false) 60 7520256 917504 147456 131072 24576 32768 0x301e0c079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
