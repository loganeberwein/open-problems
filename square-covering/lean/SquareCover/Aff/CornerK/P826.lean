import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2201 : run (boxR T) 60 589824 1769472 65536 65536 94208 98304 0x380e4070e039e00078790090270e01c3902409c382108270e780107801e4041e010279e7082409c8209082724082409c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2202 : run (boxR T) 60 720896 1703936 65536 131072 90112 98304 0x107041e01c0790c3840c39c30e1030e7810c38704301e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
