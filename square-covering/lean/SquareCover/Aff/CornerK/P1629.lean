import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4317 : run (boxR T) 60 1638400 1966080 65536 131072 319488 327680 0x108704e01c3904c830e708420c39e0c3832421c10790241c0907830e09027082409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4318 : run (boxR T) 60 1769472 1900544 65536 65536 319488 327680 0xe0c139083270c83241e02409c20c3907810380e7082420c9e432024c39c0930e041c39083279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
