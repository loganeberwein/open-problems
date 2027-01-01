import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2286 : run (boxR T) 60 1703936 1179648 131072 131072 98304 106496 0x210870e0c10721390c8410270e010279c07807010721e70381072401c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2287 : run (boxR T) 60 1703936 1441792 131072 131072 98304 106496 0x3210870e0c10721041c8790c84321c1383041c8410721e708324041c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2288 : run (boxR T) 60 1900544 1179648 65536 131072 98304 106496 0x30e039040c3827030e1e01c079c1021c07830e780c8701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
