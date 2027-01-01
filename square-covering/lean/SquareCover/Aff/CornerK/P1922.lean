import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5081 : run (boxR T) 60 1638400 589824 65536 65536 393216 401408 0x907009e0841c08790c13813041e708241070841e0241c079e0209c80872413041e041c21079c2101c807279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5082 : run (boxR T) 60 1638400 720896 65536 65536 393216 401408 0x20c390c3830e7082430e0c9e0c3824209c30e090879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5083 : run (boxR T) 60 1769472 589824 65536 65536 393216 401408 0x30e03908270c13813041e4209e0138304e4209c10708241e0241c07903804e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
