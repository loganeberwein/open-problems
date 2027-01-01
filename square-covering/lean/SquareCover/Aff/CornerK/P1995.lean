import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5269 : run (boxR T) 60 851968 131072 65536 131072 417792 425984 0x90382704209e084c210790824209c210c3830e782090827030e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5270 : run (boxR T) 60 983040 131072 65536 131072 417792 425984 0x20c90c3827082421e08241c210827904c1078130241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5271 : run (boxR T) 60 917504 393216 131072 131072 417792 425984 0x70e0c3904209c1078108270409e70c3830e40701e0409c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
