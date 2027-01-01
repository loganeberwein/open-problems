import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2979 : run (boxR T) 60 393216 393216 131072 131072 196608 204800 0xe024c390827041c3830e4210704e1e0841c2107902409c13830e70c3830e421c320c39087821304e4130e09e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2980 : run (boxR T) 60 131072 786432 131072 262144 196608 204800 0x320c90c8270213809304e4209e0824c2093820930e40701e024321c10879c130e0c3901c07810870421e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
