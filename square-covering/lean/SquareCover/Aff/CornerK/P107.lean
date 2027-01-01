import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p289 : run (boxS T true false) 60 1769472 3670016 589824 524288 32768 40960 0xc381304e430e0c39c30e04c1390c3830e7b030e04c1390c3830e70c381304e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p290 : run (boxS T true false) 60 2949120 3670016 589824 524288 32768 40960 0xc38321304e4321c30e04c13907b030e04c1390270c3830e4209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p291 : run (boxS T true false) 60 3833856 3670016 294912 524288 32768 40960 0x1c07830e1070c384e430e0c39c070e0c384c30e1390c38327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
