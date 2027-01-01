import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5324 : run (boxR T) 60 196608 393216 65536 131072 425984 434176 0x30e0c390c83270c83241e0c3830e430e0c39c30e0c390279041c107810708242039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5325 : run (boxR T) 60 327680 131072 65536 131072 425984 434176 0x107041e041c107908240701e0c39c20901c07830e782108708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
