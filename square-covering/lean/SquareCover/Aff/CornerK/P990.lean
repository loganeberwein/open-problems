import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2650 : run (boxR T) 60 1245184 1179648 65536 131072 139264 147456 0x4c027808701e70408701e0c39e0070e0c39c0c38327901c013907804c139304c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2651 : run (boxR T) 60 1179648 1441792 131072 131072 139264 147456 0x107041e0c390c3830e7041c107830e430e09e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
