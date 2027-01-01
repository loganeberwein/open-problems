import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4651 : run (boxR T) 60 851968 1441792 65536 131072 352256 360448 0x301e04c10790c13830e701c3810701e41304e0c39e04c13830e43209c1304e0c908279082421c2090782107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4652 : run (boxR T) 60 983040 1376256 65536 65536 352256 360448 0x30e0c3908270c3824209e083241c209079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4653 : run (boxR T) 60 983040 1507328 65536 65536 352256 356352 0x108270824209e0c210790841c1381304e708241c1382090704e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
