import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4397 : run (boxR T) 60 917504 1703936 131072 131072 327680 335872 0x21070841e04c390c380e7041c10781304e43040e1e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4398 : run (boxR T) 60 851968 1966080 65536 131072 327680 335872 0x90c3830e700e430e09e0c383243209c30e09082790c3832421c20908781070841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4399 : run (boxR T) 60 983040 1966080 65536 131072 327680 335872 0x90c382702430e039e0c3824209c30e0c390c380e79080e4209c30e0c390827820908708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
