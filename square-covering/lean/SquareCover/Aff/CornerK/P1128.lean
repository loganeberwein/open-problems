import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3020 : run (boxR T) 60 327680 393216 65536 131072 204800 212992 0x10270840e1e0840720c39c10830e79001e4209c01e0c3901c10782780930e090870c3841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3021 : run (boxR T) 60 458752 393216 65536 131072 204800 212992 0x3041e041c039083041e790c13830380e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3022 : run (boxR T) 60 131072 655360 131072 131072 204800 212992 0x9070824e0824c20939041c3830e70824c209382093084e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
