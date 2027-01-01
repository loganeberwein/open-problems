import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p816 : run (boxS T true false) 60 9142272 2883584 294912 262144 24576 32768 0x3041e041c10790c38107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p817 : run (boxS T true false) 60 5013504 2621440 294912 524288 32768 40960 0x10704209e041c10827904c38130e7038241c13820930e4320c9e0c8241c13b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p818 : run (boxS T true false) 60 5603328 2621440 294912 524288 32768 40960 0x30e0c390c3830e7041c10783041e413041e0c39e0c3830e430e0c39c30e0c390c827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
