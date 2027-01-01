import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2196 : run (boxR T) 60 1671168 851968 32768 65536 90112 94208 0x304e0c390704c13830e409e0382409c30e0903830e790c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2197 : run (boxR T) 60 1638400 851968 65536 65536 94208 98304 0x20930324e0380e4c304e0c13908790380e7080241c3903270e404c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2198 : run (boxR T) 60 1638400 983040 65536 65536 90112 94208 0x30e090421c10c382780701e70c0782410c0902782700724041c9e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2199 : run (boxR T) 60 1605632 983040 32768 65536 94208 98304 0x1c9001c90090272727 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
