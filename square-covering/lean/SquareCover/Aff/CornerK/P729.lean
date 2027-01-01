import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1947 : run (boxR T) 60 983040 1179648 65536 131072 65536 73728 0x90827021007878430107801e4039e1e0421c090279024c20390827830e10270c38241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1948 : run (boxR T) 60 851968 1376256 65536 65536 65536 69632 0x421e102103827870824320079c8210870c82409e410720900727203824041e09c01c9013279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
