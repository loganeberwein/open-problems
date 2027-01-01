import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4352 : run (boxR T) 60 720896 917504 65536 131072 327680 335872 0x701e01c107904209c209080e781082708240e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4353 : run (boxR T) 60 851968 655360 65536 131072 327680 335872 0x20907080e40e039e08241c0e0390382790824209c0e0390c3830e7820908270380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4354 : run (boxR T) 60 983040 655360 65536 131072 327680 335872 0x3041e0c07901c1078070421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4355 : run (boxR T) 60 917504 917504 131072 131072 327680 335872 0xe0c390c10783041e70c3830e407041e01c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
