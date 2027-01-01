import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2055 : run (boxR T) 60 1179648 917504 131072 131072 73728 81920 0x320421c3901c381072102409c8302409e7041e70c078301e4107041e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2056 : run (boxR T) 60 1376256 589824 65536 65536 73728 81920 0x130c804e4039e080e4c30e0c39079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2057 : run (boxR T) 60 1343488 688128 32768 32768 73728 77824 0x30e04c1390704c13201079078213084e409e0c38301e409c107041e01c07903830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
