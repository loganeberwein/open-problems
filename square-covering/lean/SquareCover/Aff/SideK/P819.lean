import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2365 : run (boxR T) 60 1900544 1966080 65536 131072 114688 122880 0x24c0c3939300c393030e4e4e00c39c030e7824030e4c0c3939c030e7040c39e0900c393030e4e7900e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2366 : run (boxR T) 60 2031616 1900544 65536 65536 114688 122880 0x20c90832720107840e1c041c90107279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2367 : run (boxR T) 60 2031616 2031616 65536 65536 114688 122880 0x20841c13908107270093024e4e01c102784041e024c0939c027009e0241c900c3907030e4e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
