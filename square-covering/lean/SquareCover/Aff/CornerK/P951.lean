import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2549 : run (boxR T) 60 1638400 720896 65536 65536 131072 135168 0xc383270321e10324c138320c393024e701304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2550 : run (boxR T) 60 1638400 720896 65536 65536 135168 139264 0x30e0c9082704209e030e0c39c0c3830e79080e70209c082780832701e40e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2551 : run (boxR T) 60 1769472 589824 65536 65536 131072 139264 0xe0c0907908041e7041c3832413209e041c38324107209c21079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
