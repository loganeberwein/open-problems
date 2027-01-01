import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5113 : run (boxR T) 60 983040 1966080 65536 131072 393216 401408 0x30e0c3908270c83241e0380e4320c39c30e0c39082790c1078090702409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5114 : run (boxR T) 60 1179648 1310720 131072 262144 393216 401408 0x30e01c390804e70c3830e413041e041c1079e0c830e430e0c079c20c09390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
