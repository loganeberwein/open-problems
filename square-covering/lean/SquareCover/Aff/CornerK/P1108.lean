import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2971 : run (boxR T) 60 917504 1310720 131072 262144 188416 196608 0x2090c824c1082782103830e704209e7080e4082701e0209c079e0c80e42039c300e4e0c0e0c390790c107830409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2972 : run (boxR T) 60 786432 1835008 262144 262144 188416 196608 0x10270830e42039e0824209c0e0c90827b0c381070e430e04c39c30e0c90c382780e0c3903830e70c382430e09ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
