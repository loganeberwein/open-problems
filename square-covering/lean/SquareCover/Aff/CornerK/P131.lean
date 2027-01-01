import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p347 : run (boxS T true false) 60 8331264 393216 73728 131072 0 4096 0x30e0c390c3830e70e0c81070e432041c39c0c39030e790c3830e430e0c39c3832041c390c81070e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p348 : run (boxS T true false) 60 8478720 393216 73728 131072 0 4096 0x10700e4039e030e40c39c0e0c3903830e79041c03900e780c39030e703830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
