import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5065 : run (boxR T) 60 720896 655360 65536 131072 393216 401408 0x20c02790c3830241e7038070e4027041e04c39e0241c10878130e43084e09c070e10879038241c090781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5066 : run (boxR T) 60 589824 917504 65536 131072 393216 401408 0x20903830e70320c39e0c8430e0c39c10c87901c0e0c39380e039070c3830e4039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
