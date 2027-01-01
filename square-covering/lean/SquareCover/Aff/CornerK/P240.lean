import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p647 : run (boxS T true false) 60 6119424 2490368 73728 131072 0 4096 0x107041e0c3830e430e0c39c30e0c390c3830e79041c1080e7830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p648 : run (boxS T true false) 60 6045696 2490368 147456 131072 4096 8192 0x30e0c390c38301e70c38301e40704e0409c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p649 : run (boxS T true false) 60 6266880 2162688 73728 65536 0 4096 0x103830e703830e430e0c39e0c3830e430e0c10279c30e01c102790c38090704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
