import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3161 : run (boxR T) 60 851968 65536 65536 65536 229376 237568 0x4e002790c830e70c809304e40c9e0824024e0079c2039027083241e00e039c210830e7904c820c90704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3162 : run (boxR T) 60 851968 196608 65536 65536 229376 237568 0x100e702090c82780209e420390270241e02039c30e09083279e01c0210827801e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
