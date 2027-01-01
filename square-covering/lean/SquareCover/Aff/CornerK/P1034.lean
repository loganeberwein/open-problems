import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2764 : run (boxR T) 60 1343488 851968 32768 65536 155648 159744 0x2090c07807240e0c0939c04c381304e780841c138130e7030e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2765 : run (boxR T) 60 1409024 851968 32768 65536 155648 159744 0x2039024c0e0c3902780e0c900e70c84304e024c2139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2766 : run (boxR T) 60 1376256 851968 65536 65536 159744 163840 0x30e01c07908304e7009c824300e4e080e41c30e0c07908304e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2767 : run (boxR T) 60 1376256 983040 65536 65536 155648 163840 0x10702409e080e42039c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
