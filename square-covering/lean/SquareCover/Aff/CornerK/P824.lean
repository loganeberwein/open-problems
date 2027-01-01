import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2196 : run (boxR T) 60 622592 1638400 32768 65536 90112 94208 0x21087840824209e00879e101c082420c39e0209082790841c1380c82409e78007840840e09e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2197 : run (boxR T) 60 557056 1638400 32768 65536 94208 98304 0x30e107 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2198 : run (boxR T) 60 622592 1605632 32768 32768 94208 98304 0x2039027024e0421c132080e409c0c93903279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
