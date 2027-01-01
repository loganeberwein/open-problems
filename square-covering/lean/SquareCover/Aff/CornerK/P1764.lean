import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4669 : run (boxR T) 60 1245184 1376256 65536 65536 352256 360448 0x30e09038270c13830e40704e039e0841c2103879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4670 : run (boxR T) 60 1245184 1507328 65536 65536 352256 360448 0x30e0c390c07830e70c38301e4107041e0c39e0c3824209c30e039038279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4671 : run (boxR T) 60 1376256 1179648 65536 131072 352256 360448 0x30e0c390c3830e70c382430e0c9e0c8243209c21082790c3830e430e0c39c30e0c90c38327830e090c383270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
