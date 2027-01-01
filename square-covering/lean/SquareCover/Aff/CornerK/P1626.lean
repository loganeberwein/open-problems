import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4309 : run (boxR T) 60 1441792 1703936 131072 131072 319488 327680 0x30e04c390c3830e70c38301e420c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4310 : run (boxR T) 60 1441792 1966080 131072 131072 319488 327680 0x10270409e01c107904c138210270841e708409c2108278107041e413041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4311 : run (boxR T) 60 1703936 1310720 131072 262144 319488 327680 0x301e0c3901c38301e70c3830e430e0c39e041c1381027041e41070e082420c9c09079c30e041c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
