import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1018 : run (boxS T true false) 60 8994816 4063232 147456 131072 4096 8192 0x701e00c39c030e790c3830e701c078030e700c39e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1019 : run (boxS T true false) 60 9216000 3801088 73728 131072 0 4096 0x107041e030e40c39c0c39030e79041c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1020 : run (boxS T true false) 60 9363456 3801088 73728 131072 0 4096 0x107041e030e40c39c0c39030e79041c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1021 : run (boxS T true false) 60 9289728 3801088 147456 131072 4096 8192 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
