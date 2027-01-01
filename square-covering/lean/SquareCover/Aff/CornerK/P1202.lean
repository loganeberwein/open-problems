import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3217 : run (boxR T) 60 851968 327680 65536 65536 237568 245760 0x20c930e0824c90270c0e090830e7800e09e420907024e0209c20c390279e04c832430e1c10c0e090c830e780209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3218 : run (boxR T) 60 851968 458752 65536 65536 237568 245760 0xe0390209c2093830e70c83241e0380e430e0c39c320c9079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
