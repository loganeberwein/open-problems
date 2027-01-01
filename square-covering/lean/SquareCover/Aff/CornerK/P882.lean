import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2359 : run (boxR T) 60 2031616 1245184 65536 65536 106496 114688 0x30e1c0c878704041e1e0c079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2360 : run (boxR T) 60 1966080 1441792 131072 131072 106496 114688 0x13010784041e1e0c1390c107830e7081070e42041c9c38107082432039e4041c90107270e04c203908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2361 : run (boxR T) 60 1703936 1703936 131072 131072 106496 114688 0x204c139083270830e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2362 : run (boxR T) 60 1638400 1966080 65536 131072 106496 114688 0x108708407209e0c39081304e41c204c1393810830e70420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
