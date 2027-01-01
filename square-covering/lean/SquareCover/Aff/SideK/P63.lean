import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p183 : run (boxS T true false) 60 884736 3670016 294912 524288 24576 32768 0x1c07830e7000e700c39e0209c0c380e79e0c3830e420c39c130e0c1390830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p184 : run (boxS T true false) 60 1769472 3670016 589824 524288 24576 32768 0x1c07830e700701e0c39e041c107b00701e0c39c01c07830e780907030e4209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p185 : run (boxS T true false) 60 2949120 3670016 589824 524288 24576 32768 0x1c07830e700701e0c39e041c107b00701e0c39c01c07830e78107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
