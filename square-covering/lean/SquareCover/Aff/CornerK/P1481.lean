import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3939 : run (boxR T) 60 1376256 1179648 65536 131072 294912 303104 0x10701e032420c9c107902409c3820c90c830e702409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3940 : run (boxR T) 60 1507328 1179648 65536 131072 294912 303104 0x32090c827024209e041c0e090382790c382430e0c39c20c90c830e782108270382430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
