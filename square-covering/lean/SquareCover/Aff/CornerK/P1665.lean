import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4406 : run (boxR T) 60 1507328 1966080 65536 131072 327680 335872 0x90c3827080e430e09e0c38241c30e0908790841c0e0908783041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4407 : run (boxR T) 60 1703936 1310720 131072 262144 327680 335872 0x10827041e021c39084c381304e70c3830e430e0c39e041c07830e4107041e0c39c30e0c39041c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4408 : run (boxR T) 60 1900544 1179648 65536 131072 327680 335872 0x21087041e0409c1079041c107809027041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
