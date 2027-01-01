import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4400 : run (boxR T) 60 1310720 1310720 262144 262144 327680 335872 0x32090c3832708243209e0c3830e430e0c39c30e0c90c3830e7b082421c3209082782090c82700782430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4401 : run (boxR T) 60 1179648 1703936 131072 131072 327680 335872 0x30e0c3903830e7041c10781304e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4402 : run (boxR T) 60 1114112 1966080 65536 131072 327680 335872 0x90c382702430e09e0c382421c30e0908790841c2107810702421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
