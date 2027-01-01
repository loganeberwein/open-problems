import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2311 : run (boxR T) 60 1933312 1114112 32768 65536 106496 110592 0x10c382708430e09e01c07904c13830e409c321304e01c087903830e7830e09080e70c382430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2312 : run (boxR T) 60 1900544 1114112 65536 65536 110592 114688 0x103270e0409c84090270e01c10879c10327904c809320c10790c8703241e70c840e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2313 : run (boxR T) 60 1900544 1245184 65536 65536 106496 114688 0x41c90c810c870e70e0430e09c090c80e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
