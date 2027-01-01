import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p236 : run (boxS T true false) 60 4497408 3276800 73728 131072 45056 49152 0xc39070241e0c383241c2107904c38130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p237 : run (boxS T true false) 60 4644864 3276800 73728 131072 45056 49152 0x1c07904c138304e70070e430e0c9e01c078107041e430e0c39c070e041c1390c827908241c107810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
