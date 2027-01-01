import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2574 : run (boxR T) 60 1179648 1441792 131072 131072 131072 139264 0x30e090870c82421e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2575 : run (boxR T) 60 1376256 1179648 65536 131072 131072 139264 0x21c07830e7030e0c39e030e1c9004e4c04e04c3938130e0c3930c07830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2576 : run (boxR T) 60 1507328 1179648 65536 131072 131072 139264 0x70e09038324c32138130409e7013009e021c079e0840701e01c39c0c3830e790c809301381304e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2577 : run (boxR T) 60 1441792 1441792 131072 131072 131072 139264 0x304e039041c80704e70c38324209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
