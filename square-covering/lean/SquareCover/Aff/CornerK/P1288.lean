import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3450 : run (boxR T) 60 720896 983040 65536 65536 262144 270336 0x1070824070824209e008279e041c209008780e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3451 : run (boxR T) 60 851968 589824 65536 65536 262144 270336 0xe0390c3830e7041c138107041e430e04c1079e040e039c070421e01c108279041c10781070824e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3452 : run (boxR T) 60 851968 720896 65536 65536 262144 270336 0x2108700783243041e01079e08241c0e0c390078279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3453 : run (boxR T) 60 983040 655360 65536 131072 262144 270336 0x304e04c09390c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
