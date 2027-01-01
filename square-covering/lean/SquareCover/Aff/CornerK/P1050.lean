import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2808 : run (boxR T) 60 917504 655360 131072 131072 163840 172032 0xe0c3930c3830e4e0c381304e4c30e0c390790c383270c3830e4c30e0c3907830e0c90270c8409e430e09e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2809 : run (boxR T) 60 917504 917504 131072 131072 163840 172032 0x10704e0c39040270209e0209c0879c0209c8780321c870e70c3832430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
