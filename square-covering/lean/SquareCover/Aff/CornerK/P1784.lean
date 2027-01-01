import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4723 : run (boxR T) 60 1376256 983040 65536 65536 360448 368640 0xe0c3903830e70c1078107041e43041e041c1079e041c107810701e413041e041c139c1070e0c39041c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4724 : run (boxR T) 60 1507328 917504 65536 131072 360448 368640 0x2107082409e082409c0e0c13903830e790c090780902703830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4725 : run (boxR T) 60 1703936 131072 131072 131072 360448 368640 0x30e0c390c3830e70c209380930824e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
