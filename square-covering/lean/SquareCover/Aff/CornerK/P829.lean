import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2210 : run (boxR T) 60 983040 2031616 65536 65536 90112 98304 0x1087201c210279082409c81087024e70e01078243084209e0079c1320421c9009027279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2211 : run (boxR T) 60 1179648 1310720 131072 262144 90112 98304 0x2024c09390382704c0902781070824c0c907821070c804e420139e42039e40720c1079e038401e039c2039041c81070e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
