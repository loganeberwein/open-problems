import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p116 : run (boxS T true false) 60 294912 3932160 294912 262144 16384 24576 0x30e43209c0c90380e7830e0c3908270c8213240e09e7001c0790c3830e7030e4e0c38303824e4320c9c320c8324c939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p117 : run (boxS T true false) 60 884736 3670016 294912 524288 16384 24576 0x4c138107041e701304209e041c108279e0c38107041e430e041c1079c30e041c10790c3810704e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
