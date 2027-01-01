import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p248 : run (boxS T true false) 60 147456 3932160 147456 262144 8192 16384 0xc3830e70301e0c39e030e0c39c04c138304e790c3830e409c3213820c39304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p249 : run (boxS T true false) 60 442368 3932160 147456 262144 8192 16384 0xc3830e7030e0c39e030e0c39c0c3830e790c380e41c30e0c3902782039080e703830e420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
