import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2315 : run (boxR T) 60 1703936 917504 131072 131072 106496 114688 0x4e41c024c139390327004c39381304e04c3930c38070e4e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2316 : run (boxR T) 60 1900544 589824 65536 65536 106496 110592 0x80e7030e0c39e030e1c90c381304e7030e1c80e430e084c0c9079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2317 : run (boxR T) 60 1900544 589824 65536 65536 110592 114688 0x30e0c39070c383241e01c84320139c027901070e70c841c0780270209e40c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
