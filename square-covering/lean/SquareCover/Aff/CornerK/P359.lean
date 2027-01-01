import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p981 : run (boxS T true false) 60 8478720 3538944 73728 131072 0 4096 0x107041e030e40c39c0e0c3903830e79041c10780c39030e703830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p982 : run (boxS T true false) 60 8404992 3538944 147456 131072 4096 8192 0x3041e0c10790c10783041e70c381070e430e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p983 : run (boxS T true false) 60 8626176 3276800 73728 131072 0 4096 0x107041e030e40c39c0c39030e79041c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
