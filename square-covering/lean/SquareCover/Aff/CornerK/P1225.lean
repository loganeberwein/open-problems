import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3277 : run (boxR T) 60 983040 131072 65536 131072 245760 253952 0x20908270380e430e0c39e0824209c2090380e79080e4209c209027820908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3278 : run (boxR T) 60 851968 327680 65536 65536 245760 253952 0x304e0c390c3830e70c8130e40c9e0c813240e0079c2090704e0209c20c3902790c8130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
