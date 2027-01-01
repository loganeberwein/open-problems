import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3849 : run (boxR T) 60 851968 131072 65536 131072 294912 303104 0x20908708241e08241c20907908241c10782107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3850 : run (boxR T) 60 983040 131072 65536 131072 294912 303104 0xe0390c3830e70c8324209e0380e430e0c39c320c908790824c2093820c9308241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3851 : run (boxR T) 60 851968 327680 65536 65536 294912 303104 0x30e0c390c83270c3830e4209e0c3830e43209c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
