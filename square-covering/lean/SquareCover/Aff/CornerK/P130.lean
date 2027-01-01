import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p345 : run (boxS T true false) 60 8478720 131072 73728 131072 0 4096 0x10700e4039e030e40c39c0e0c3903830e79041c03900e780c3900701e703830e430e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p346 : run (boxS T true false) 60 8404992 131072 147456 131072 4096 8192 0x3041e0c10790c138304e70c38090270e4130c380e4e04c0e03939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
