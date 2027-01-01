import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p627 : run (boxS T true false) 60 5824512 2490368 73728 131072 0 4096 0x20390c3830e70c3830e4320c9e0c383009e430e02409c09079c130e02409c09390c8790c8324c83204c9327 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p628 : run (boxS T true false) 60 5750784 2490368 147456 131072 4096 8192 0x704e040c9c0c902790c8093270c809324e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p629 : run (boxS T true false) 60 5455872 2752512 147456 131072 0 4096 0xe0c390c3830e70c3830e4e0c07800e702409e4130e0241c139c130e024c939032703241e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
