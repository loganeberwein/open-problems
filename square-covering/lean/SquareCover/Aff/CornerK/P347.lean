import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p954 : run (boxS T true false) 60 7225344 4063232 147456 131072 0 4096 0x1304e030e40c39c0c39030e790c380c39030e7030e40c39e704c1380c39030e7030e40c39e430e030e40c39c0c39030e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p955 : run (boxS T true false) 60 7225344 4063232 147456 131072 4096 8192 0x30e0c39030e70c3830e40c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
