import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3327 : run (boxR T) 60 589824 1376256 65536 65536 249856 253952 0x10704e0c027904c107813041e70421c082780701e42108704209e01c090879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3328 : run (boxR T) 60 589824 1507328 65536 65536 245760 253952 0x10c8327040e1e009c079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3329 : run (boxR T) 60 720896 1441792 65536 131072 245760 253952 0x2090c3830e70430e0c39e0430e0c39c0c3830e790c3830e409c301e0c107903830e780e0908270380e430e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
