import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p618 : run (boxS T true false) 60 7667712 1572864 589824 524288 57344 65536 0x107041e0421c10c387b041c107810c827041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p619 : run (boxS T true false) 60 8552448 1572864 294912 524288 57344 65536 0x30e0c390c3830e7041e0c3830e430e0c39c1087b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p620 : run (boxS T true false) 60 9142272 1572864 294912 524288 57344 65536 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p621 : run (boxS T true false) 60 5013504 2359296 294912 262144 0 8192 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
