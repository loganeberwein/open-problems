import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2524 : run (boxR T) 60 1572864 1572864 524288 524288 180224 188416 0x3b0832e0c830ec30e04c13bb0c82c20b83009e01c038327b0240e0c39c0c3830e780c8704eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2525 : run (boxR T) 60 262144 524288 262144 524288 188416 196608 0xc38327041e0824c13b0241c38130ee082c23b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2526 : run (boxR T) 60 786432 262144 262144 262144 188416 196608 0x20b0832e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
