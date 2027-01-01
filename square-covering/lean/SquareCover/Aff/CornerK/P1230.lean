import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3289 : run (boxR T) 60 917504 655360 131072 131072 245760 253952 0xe0390c3830e70c10783041e410701087801e42108270c824e0209c20939e041c0e03901c138304e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3290 : run (boxR T) 60 917504 917504 131072 131072 245760 253952 0x2108270380e4301e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3291 : run (boxR T) 60 1179648 131072 131072 131072 245760 253952 0xe0390c3830e70c3830e430824209e0c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
