import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4890 : run (boxR T) 60 851968 917504 65536 131072 376832 385024 0x304e0c13907041c0780701e404e0c39e0c380e421c3210879041c1381070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4891 : run (boxR T) 60 983040 917504 65536 131072 376832 385024 0x30e0c3903830e70c830e43209e0c38324320c9c209082790830e4209c20908278320908270841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
