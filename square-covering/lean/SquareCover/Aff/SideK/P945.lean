import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2730 : run (boxR T) 60 131072 917504 131072 131072 434176 442368 0x701e01c0790209380930824039e702420903830e7030e0c39e082430e0c39c0c83279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2731 : run (boxR T) 60 393216 786432 131072 262144 434176 442368 0x3038301e4e0c07b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2732 : run (boxR T) 60 589824 131072 65536 131072 434176 442368 0x8270824209e0209c209082790c830e4321c830e0c3903270324e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
