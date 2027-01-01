import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4681 : run (boxR T) 60 1507328 1703936 65536 131072 352256 360448 0xe0c3903830e70c3832430e0c9e0c8243209c21079080e42039c30e090c827820c90c3830e70824320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4682 : run (boxR T) 60 1376256 1966080 65536 131072 352256 360448 0x32090c82708421e041c1390c8243209c2108781070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4683 : run (boxR T) 60 1507328 1900544 65536 65536 352256 360448 0xe0c10790383041e7041c3830e41070e0c9e0c382430e09c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
