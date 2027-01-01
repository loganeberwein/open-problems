import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2605 : run (boxR T) 60 1572864 1572864 524288 524288 286720 294912 0x308e082c203bb0380ec320cb830e0c3b0c830eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2606 : run (boxR T) 60 524288 524288 524288 524288 294912 303104 0xe0b0108278304ee038070ec320cbb0824c82c0e0c3b80e0cb08ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2607 : run (boxR T) 60 1572864 524288 524288 524288 294912 303104 0x30e0c3b0c383041ee0381301ec304e01c3bb041c381070ec320cb810701e041c3b0c830eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
