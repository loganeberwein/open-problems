import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5050 : run (boxR T) 60 65536 655360 65536 131072 393216 401408 0x2090c3830e7082430e0c39e0c382421c30e09087903824209c30e090878108704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5051 : run (boxR T) 60 196608 589824 65536 65536 393216 401408 0x30e090270824209e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5052 : run (boxR T) 60 196608 720896 65536 65536 393216 401408 0x70409e0409c10827908241c0782130e704c820932430e039e0421c20938304e4321c30e090879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
