import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2966 : run (boxR T) 60 589824 1114112 65536 65536 188416 196608 0x30e0c390c107830e70c83241320c9e08430e09c2108279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2967 : run (boxR T) 60 589824 1245184 65536 65536 188416 196608 0x300c9e0209c0790c0e0393803930c38324e70c82430e0c93084e084c08279e01c83240e0c93084e0c84c39c101c38070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2968 : run (boxR T) 60 720896 1114112 65536 65536 188416 196608 0x9027080e40e0c39e080e42039c30e090c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
