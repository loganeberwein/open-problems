import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3111 : run (boxR T) 60 983040 131072 65536 131072 221184 229376 0x209038270824e0842039c2090790209c807242024c39c10830e78070e0420c39c093908324c38209327032430e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3112 : run (boxR T) 60 917504 393216 131072 131072 221184 229376 0x30e0390c209082783084209e70824209c209382108270824e420930e0824c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
