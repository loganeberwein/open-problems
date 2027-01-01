import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5370 : run (boxR T) 60 2031616 65536 65536 65536 425984 434176 0x30e0c3901c078304e70c38301e4107041e04c139e0c3830e4209c304e0c39038279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5371 : run (boxR T) 60 2031616 196608 65536 65536 425984 434176 0x908270242039e082430e0c39c20390c38301e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5372 : run (boxR T) 60 1966080 393216 131072 131072 425984 434176 0x30e0c3901c07810270409e70c38301e407041e0409c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
