import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1958 : run (boxR T) 60 1146880 622592 32768 32768 67584 69632 0x102721024c8041e701e01c041c879041c381304c824e700724024c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1959 : run (boxR T) 60 1114112 589824 65536 65536 69632 73728 0x3241c903270841e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1960 : run (boxR T) 60 1114112 720896 65536 65536 65536 73728 0xc9010727041e0c3824107210421c8270409e01c0879c0c901027279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
