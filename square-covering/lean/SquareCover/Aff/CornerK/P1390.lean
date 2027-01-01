import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3717 : run (boxR T) 60 1114112 1900544 65536 65536 278528 286720 0x20c1390810727083241e0c1078301e43041e09c1070e0421c0790c381304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3718 : run (boxR T) 60 1114112 2031616 65536 65536 278528 286720 0x320c90c81070e70420c9e0c3830e4301e0c39c20c9083279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3719 : run (boxR T) 60 1245184 1900544 65536 65536 278528 286720 0xe0904c1087807041e70c3830e40827009e01c39e08430e0c39c0e0390c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
