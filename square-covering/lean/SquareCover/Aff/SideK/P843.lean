import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2434 : run (boxR T) 60 786432 1572864 262144 524288 139264 147456 0x2039027024e02430e09c1087b01087021ee04c1380c3830e70321ec30e01c0827bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2435 : run (boxR T) 60 1179648 1310720 131072 262144 139264 147456 0x20907041e0c3830e404e04c39c32090c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2436 : run (boxR T) 60 1376256 1179648 65536 131072 139264 147456 0x321030e7030e0c9e0321c3907 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
