import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4370 : run (boxR T) 60 1966080 655360 131072 131072 327680 335872 0x10708421e08070e42041c39c102790409c21078320409c390c8090270e702409e7041c107810704e4107041e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4371 : run (boxR T) 60 1966080 917504 131072 131072 327680 335872 0x902708421e0832420c9c2090279041c21087820c9083270241e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
