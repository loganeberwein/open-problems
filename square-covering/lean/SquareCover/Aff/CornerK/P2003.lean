import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5289 : run (boxR T) 60 1769472 393216 65536 131072 417792 425984 0x107041e04209c108279082420c39c2090830e7820c390c3830e70830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5290 : run (boxR T) 60 1900544 131072 65536 131072 417792 425984 0x30e0c3904c1380e70c380701e41304e0c39e0c382421c30e0908790841c2107830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5291 : run (boxR T) 60 2031616 131072 65536 131072 417792 425984 0x30e0c390c38270c3830e41304e09e0c38241c30e0908790841c2107830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
