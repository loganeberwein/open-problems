import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2305 : run (boxR T) 60 1245184 1966080 65536 131072 106496 114688 0x107010780e430384039e0079e0c2108790830e421c070409e0c1390c81308241e780830e701078401e0c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2306 : run (boxR T) 60 1441792 1703936 131072 131072 106496 114688 0xc3907081304e421e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2307 : run (boxR T) 60 1376256 1966080 65536 131072 106496 114688 0x701e090c38130e41c20c3907810c3830e70320c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
