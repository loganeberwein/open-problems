import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5055 : run (boxR T) 60 327680 655360 65536 131072 393216 401408 0x30e0c390804e70c8324107080e40e0c39e0421c3210879e0c383240e09c0e03904c3830e790841c209078107084e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5056 : run (boxR T) 60 458752 655360 65536 131072 393216 401408 0x1070380e409e080e4c30e0c3907904c10783041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
