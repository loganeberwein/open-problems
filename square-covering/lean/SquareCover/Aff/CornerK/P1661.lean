import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4395 : run (boxR T) 60 589824 2031616 65536 65536 327680 335872 0x20c3901c07830e708301e40701e04c139e04c13830e430e09c130421e0c1390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4396 : run (boxR T) 60 720896 1966080 65536 131072 327680 335872 0xc3901c07830e70830e40701e0c39e0c380e4209c30e0c390382790824209c30e090827820907082421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
