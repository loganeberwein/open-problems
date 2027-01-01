import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2510 : run (boxR T) 60 1867776 1245184 32768 65536 126976 131072 0x210c3802701e70070e0c39e030e0c39c0c879021c3804c3930c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2511 : run (boxR T) 60 1933312 1245184 32768 65536 126976 131072 0x70240e0c39e0240e0c39c009c0878070e790c090278090270e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2512 : run (boxR T) 60 2031616 1114112 65536 65536 122880 131072 0x107080e42039e0801e4201079c302409e0421c39041c090278210870e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
