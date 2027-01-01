import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5277 : run (boxR T) 60 1376256 131072 65536 131072 417792 425984 0x30e01c3904c13830e70c3830e41304e09e0c382421c30e0908790841c2107830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5278 : run (boxR T) 60 1507328 131072 65536 131072 417792 425984 0x30e01c07904c13830e70c380701e41304e0c39e0c382421c30e0908790841c21078130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
