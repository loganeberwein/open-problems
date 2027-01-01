import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2993 : run (boxR T) 60 589824 851968 65536 65536 196608 204800 0x203908270c13813009e40e0c39e0c10780702039e430e0c0939c00e700e1e04321c3904c20c9380e024c907084e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2994 : run (boxR T) 60 589824 983040 65536 65536 196608 204800 0xe0390c3830e703830e40e0c39e0c38304e430e041c39c30e041c390c381070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
