import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p287 : run (boxS T true false) 60 4423680 3932160 294912 262144 24576 32768 0x1c0301e78070301e0c1079e7000270e700c39e030e04c39c0c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p288 : run (boxS T true false) 60 589824 3670016 589824 524288 32768 40960 0x1c0781070841e430e0c39c30e084c1390c107830e7b008270209e041c2090879084c38130e70c38209304e421ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
