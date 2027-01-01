import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4490 : run (boxR T) 60 1179648 1703936 131072 131072 335872 344064 0x1070841e04c1390c380e708241c20908781070841e413041e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4491 : run (boxR T) 60 1179648 1966080 131072 131072 335872 344064 0x301e0409c079009c1030e7820c39070830e421e70c38070409e410830e70420c39e0830e4209c20c3908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4492 : run (boxR T) 60 1441792 1703936 131072 131072 335872 344064 0x210704e04c390c3832704c1078304e430e09e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
