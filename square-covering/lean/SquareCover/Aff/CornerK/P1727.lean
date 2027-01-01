import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4569 : run (boxR T) 60 851968 1638400 65536 65536 344064 348160 0x301e0c390c3830e708241c209078304e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4570 : run (boxR T) 60 851968 1638400 65536 65536 348160 352256 0x3870c80e430e0c39e04c108279082421c209381070841e7083240c9c027830e0c1390c8270c81324e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
