import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2782 : run (boxR T) 60 1114112 1245184 65536 65536 159744 163840 0x30e0c39070c840e0c39e0c840e0c39c10c3832790870430e0c9c08780870e4200e0c939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2783 : run (boxR T) 60 1245184 1114112 65536 65536 155648 163840 0xe108704e04c39 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2784 : run (boxR T) 60 1245184 1245184 65536 65536 155648 159744 0xe09304e04c3930c078070e4e0c07830e4c30e0c900e79070c38324039c210c3830e78210c3830e7030e0c9e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
