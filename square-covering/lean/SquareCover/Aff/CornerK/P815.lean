import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2175 : run (boxR T) 60 1769472 393216 65536 131072 90112 98304 0x304e0c3930c3830e40c39e0c38430e0c39c3210c3830e7901c078301e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2176 : run (boxR T) 60 1900544 131072 65536 131072 90112 98304 0x7021e01c079070209c082780870209e404e00e03939e01c0780701e41c0701e01c079020938130824e790c13830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
