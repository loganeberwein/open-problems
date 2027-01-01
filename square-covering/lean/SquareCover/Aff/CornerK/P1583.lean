import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4198 : run (boxR T) 60 1769472 1179648 65536 131072 311296 319488 0x9082704209e0c382430e09c20c90832790832430e0c39c20908327830e0390c3830e70832430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4199 : run (boxR T) 60 1703936 1441792 131072 131072 311296 319488 0x90270e0824209c090327902409c0782090382703240c9e70c38070e4070e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
