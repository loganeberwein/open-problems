import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2318 : run (boxR T) 60 1900544 720896 65536 65536 106496 114688 0x2041c908107272041c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2319 : run (boxR T) 60 2031616 589824 65536 65536 106496 110592 0x30e0c39070c3841e0409c0827930c8409c082780830e700e0c9e40c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2320 : run (boxR T) 60 2031616 589824 65536 65536 110592 114688 0x20c3930c3830e4e0c3830e4c30e0c3939070c3830e4c30e0c3907830e0c39070c383241e4041e039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
