import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5097 : run (boxR T) 60 131072 1310720 131072 262144 393216 401408 0x20908270824209e0830e410701e01c39c20c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5098 : run (boxR T) 60 393216 1310720 131072 262144 393216 401408 0x32090c830e703824209e0c3830e430e0c39c30e0c3904c13830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
