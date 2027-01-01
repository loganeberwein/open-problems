import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3369 : run (boxR T) 60 1179648 786432 131072 262144 253952 262144 0x2090c827084209e0421c087830e4093024e0c3840c9c30e10279c08701e0c3904c13832102708409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3370 : run (boxR T) 60 1376256 655360 65536 131072 253952 262144 0x10c38270421e01c0790241c0907830e10830e70c3840c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3371 : run (boxR T) 60 1507328 655360 65536 131072 253952 262144 0x10c38270430e09e01c0790241c0907830e10830e70c38420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
