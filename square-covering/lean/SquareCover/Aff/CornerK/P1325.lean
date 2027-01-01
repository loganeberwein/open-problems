import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3551 : run (boxR T) 60 1703936 262144 131072 262144 270336 278528 0x2090c3830e7082430e09e01c38301e410c82704209e04209c1079c30e0c39041c07807041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3552 : run (boxR T) 60 1900544 131072 65536 131072 270336 278528 0x108701e01c10790c8240c870e0c39c2090c3830e782090c3830e70843209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3553 : run (boxR T) 60 2031616 65536 65536 65536 270336 274432 0x30e0c390824209c210827820908270209e70c383240827021e0209c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
