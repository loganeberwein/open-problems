import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2483 : run (boxR T) 60 1703936 1310720 131072 262144 155648 163840 0x901c07810c38700e430e09e70324070e024321c108279e0c841c21381304e4320c9c30e0c90827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2484 : run (boxR T) 60 1966080 1310720 131072 262144 155648 163840 0x30e7040e0c39e0409c084e03903827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2485 : run (boxR T) 60 1835008 1835008 262144 262144 155648 163840 0x20cb0380ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2486 : run (boxR T) 60 262144 524288 262144 524288 163840 172032 0x9304e041c3b0380e4209c20938130ee0382c30e3b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
