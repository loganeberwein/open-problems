import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2659 : run (boxR T) 60 1572864 524288 524288 524288 376832 385024 0x130e041c20907b0c38072e08c13041e3b082c300e409e0c0907b810827021e024c209027b01382090827030e0c9eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2660 : run (boxR T) 60 524288 1572864 524288 524288 376832 385024 0x3210c870e0c8430e09c107b0c832e0c382430e09c107832090c827041ec320cbb082c20b820c3b083030e0c39eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
