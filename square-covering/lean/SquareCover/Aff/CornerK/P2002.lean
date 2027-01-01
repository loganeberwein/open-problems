import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5287 : run (boxR T) 60 1769472 131072 65536 131072 417792 425984 0x30e01c07904c13830e70c380701e41304e0c39e0c382421c30e0908790841c210781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5288 : run (boxR T) 60 1638400 393216 65536 131072 417792 425984 0x107041e04209c108279082420c39c2090830e7820c390c3830e70830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
