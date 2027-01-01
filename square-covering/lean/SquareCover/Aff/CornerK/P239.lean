import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p645 : run (boxS T true false) 60 5971968 2424832 73728 65536 0 4096 0x203903830e70c3830e430e0c9e0c38301e40704e009c09079c0704e0409c090790c813279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p646 : run (boxS T true false) 60 5971968 2555904 73728 65536 0 4096 0x107042039e0c3830e430e0c39c30e0c390c38301e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
