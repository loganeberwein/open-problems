import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2366 : run (boxR T) 60 1900544 1966080 65536 131072 106496 114688 0x2041c908107270421e041c209082790810704e42041c9c204c13907810830e7082420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2367 : run (boxR T) 60 2031616 1966080 65536 131072 106496 114688 0x1087010784041e1e0c39081304e41c041e04c139010787810830e70420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2368 : run (boxR T) 60 262144 262144 262144 262144 114688 122880 0xc3830e70430e0c39e01c107b082430e0c39c090c87820c3908270824ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
