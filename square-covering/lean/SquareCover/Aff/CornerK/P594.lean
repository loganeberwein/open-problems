import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1596 : run (boxS T true true) 60 8552448 3833856 294912 294912 24576 32768 0x107041e04c107901078270241e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1597 : run (boxS T true true) 60 8552448 4423680 294912 294912 24576 32768 0x10c3830e704320c9e01c079041c10780c39070138304e41e701c38070e4304e0c8324c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1598 : run (boxS T true true) 60 9142272 3833856 294912 294912 24576 32768 0x1304e04c1390704c1381304e421e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
