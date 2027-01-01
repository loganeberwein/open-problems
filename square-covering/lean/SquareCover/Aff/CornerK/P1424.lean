import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3800 : run (boxR T) 60 294912 1769472 32768 65536 286720 290816 0x30e0390c3830e70c83241e0380e430e0c39c320c39027903241c1078320c907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3801 : run (boxR T) 60 360448 1769472 32768 65536 286720 290816 0x7040e039e0c079040e039c30e0c390c830e78103870380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3802 : run (boxR T) 60 294912 1769472 32768 65536 290816 294912 0x320c390327041e0c3830e4320c9c1079041c138107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
