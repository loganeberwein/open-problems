import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1937 : run (boxR T) 60 720896 131072 65536 131072 65536 73728 0x102704209e04209c03830e79030e0c39c0c38301e780c3830e70301e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1938 : run (boxR T) 60 655360 393216 131072 131072 65536 73728 0x30e04c1390078703804e4209c3204c902781070241c090780708241e420c39e41072041c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1939 : run (boxR T) 60 851968 131072 65536 131072 65536 73728 0x13041e041c10279030e0c39c0c3830e780c3830e7030e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
