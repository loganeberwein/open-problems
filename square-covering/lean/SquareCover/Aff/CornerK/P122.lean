import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p324 : run (boxS T true false) 60 7593984 917504 73728 131072 0 4096 0x30e030e40c39c0c39030e79009c0390c830e780c39038301e7038301e430e041c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p325 : run (boxS T true false) 60 7520256 917504 147456 131072 4096 8192 0x30e0c0790c38301e70c38130241e430e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p326 : run (boxS T true false) 60 7815168 131072 147456 131072 0 8192 0x30e104c13830e70c3841304e0c39e03830e40701e00c39c030e79c30e0c3901c078030e700c39e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
