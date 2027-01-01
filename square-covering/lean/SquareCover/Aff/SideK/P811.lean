import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2345 : run (boxR T) 60 1179648 1703936 131072 131072 114688 122880 0x3209082704e0841c0907904c381070e70c8324209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2346 : run (boxR T) 60 1114112 1966080 65536 131072 114688 122880 0x30e084c908270c38241e04c38130e420c9c30e090279041c382090704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2347 : run (boxR T) 60 1245184 1900544 65536 65536 114688 122880 0x1304e0c10790c380e70c8324209e0380e421c1072041c908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
