import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2755 : run (boxR T) 60 1179648 262144 131072 262144 155648 163840 0x210870e0c3908421c3830e70c824321e041c383241070e0c9c21087b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2756 : run (boxR T) 60 1441792 262144 131072 262144 155648 163840 0x20c1390830e70c090780902708421e43041e02409c210879e080e42039c3041e041c21390c10781070e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
