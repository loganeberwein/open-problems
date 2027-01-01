import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p326 : run (boxS T true false) 60 7962624 524288 294912 524288 32768 40960 0x10c380701e70380e430e01c0380e79e3 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p327 : run (boxS T true false) 60 8847360 524288 589824 524288 32768 40960 0x20c390c380701e70c3830e430e01c079e30c3830e430e01c0879c090c380701e78e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p328 : run (boxS T true false) 60 5013504 524288 294912 524288 40960 49152 0xc387030e1e0c39030e0c3930c3830e4e7030e1c0c387830e40c3830e4c30e0c3939e3 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
