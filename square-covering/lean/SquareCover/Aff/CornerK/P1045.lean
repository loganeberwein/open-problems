import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2796 : run (boxR T) 60 1441792 1966080 131072 131072 155648 163840 0x30e041c10790c38130409e70c039027820c139080e70c8324321e410702409e080e4209c210879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2797 : run (boxR T) 60 1703936 1179648 131072 131072 155648 163840 0x30e1070c384e0c1390c83270c384c30e13830e42039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
