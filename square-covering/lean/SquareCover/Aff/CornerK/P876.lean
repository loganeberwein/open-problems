import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2342 : run (boxR T) 60 1310720 1310720 262144 262144 106496 114688 0x102704209e040c82701e09c01e090421c2102780421e7b080e43209c107801c901327041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2343 : run (boxR T) 60 1179648 1703936 131072 131072 106496 114688 0x241e04c304e010790790380e70802409c90704e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2344 : run (boxR T) 60 1114112 1900544 65536 65536 106496 114688 0x204c1390701304e41e01c804e4093201c9c820901078270324e409320801e4209c39c0830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
