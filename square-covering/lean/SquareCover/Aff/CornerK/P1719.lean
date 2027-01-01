import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4546 : run (boxR T) 60 1966080 786432 131072 262144 344064 352256 0x20390c3830e70c383041e430e0c1079e0c3830e410c832701e01c39c30e0c10790c383041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4547 : run (boxR T) 60 131072 1179648 131072 131072 344064 352256 0x701e01c107904209c20907809082708241e7041c1381070e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4548 : run (boxR T) 60 131072 1441792 131072 131072 344064 352256 0x10704e04c390c3830e704c13830e407041e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
