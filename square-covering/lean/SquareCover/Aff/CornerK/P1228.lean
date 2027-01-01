import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3284 : run (boxR T) 60 720896 720896 65536 65536 245760 253952 0x41e0079041c21380704e70824c21082781301e4210870841e01c1079e00780e4304e0c139c13204c9010780e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3285 : run (boxR T) 60 589824 851968 65536 65536 245760 253952 0x2093084209e084c0879084209c20907807041e7082421c810704e4204c9e04c81324041e039c10704e01c3904c830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
