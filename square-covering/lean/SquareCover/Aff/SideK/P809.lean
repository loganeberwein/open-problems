import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2340 : run (boxR T) 60 720896 1900544 65536 65536 114688 122880 0x20c90272038041e432039c20c90279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2341 : run (boxR T) 60 720896 2031616 65536 65536 114688 122880 0x304e0c2102790c804e70c380930e409e0c3840841e0c39c2090270e084209c3904c8209027024e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2342 : run (boxR T) 60 917504 1703936 131072 131072 114688 122880 0x107013801e432039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
