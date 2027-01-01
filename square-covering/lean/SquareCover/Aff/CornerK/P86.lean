import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p234 : run (boxS T true false) 60 4202496 4063232 73728 131072 0 4096 0x30e0c390c3830e7038324e041c0907810830e70c3830e420c9e41320830e4c9c30e0c8324c13939030e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p235 : run (boxS T true false) 60 4349952 3997696 73728 65536 0 4096 0xe0c390c3830e70c3830e4e0c07800e7080e420c39e410704e0830e40c9c0939c10704e0830e4c939 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
