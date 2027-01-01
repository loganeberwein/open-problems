import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2471 : run (boxR T) 60 2031616 589824 65536 65536 122880 131072 0x300e409e00e4039c302409e041c390c1078107279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2472 : run (boxR T) 60 1998848 688128 32768 32768 122880 126976 0x300e409e0093809304e41c1304e04c093939 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2473 : run (boxR T) 60 1998848 753664 32768 32768 122880 126976 0x1038301e70241304039e02039c0c3830e79e08402700e0c39e030e1c079c030e1c07879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2474 : run (boxR T) 60 2064384 720896 32768 65536 122880 126976 0x93084039e0039c10c3830039e79080304e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
