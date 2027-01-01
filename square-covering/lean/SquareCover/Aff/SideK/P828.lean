import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2389 : run (boxR T) 60 1376256 2031616 65536 65536 122880 131072 0x70039e04301e09c0390039c0830e78130841e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2390 : run (boxR T) 60 1507328 1966080 65536 131072 122880 131072 0xe01c087900e4c20c39087804e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2391 : run (boxR T) 60 1703936 1179648 131072 131072 122880 131072 0x30e09030e4c30e13832130e7030e01c39e0070e0c39c0c8790030e4e70070e09c078070e4030e4e0c3830e4c320939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2392 : run (boxR T) 60 1703936 1441792 131072 131072 122880 131072 0x3041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2393 : run (boxR T) 60 1900544 1114112 65536 65536 122880 131072 0x1 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
