import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2513 : run (boxR T) 60 2031616 1245184 65536 65536 122880 126976 0x2704e04c0790804e7041c09038301e78103830e7030e0c9e4302409e0130c824e41c0c93084e04c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2514 : run (boxR T) 60 2031616 1245184 65536 65536 126976 131072 0xe0c1390704c13813041e42039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2515 : run (boxR T) 60 1900544 1376256 65536 65536 122880 131072 0x302409e02409c390c090278090270e708421c3832430e0c9e0c38243209c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
