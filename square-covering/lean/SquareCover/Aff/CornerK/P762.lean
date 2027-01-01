import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2034 : run (boxR T) 60 720896 1179648 65536 131072 73728 81920 0x107041e04c138409c1304e100e7904c138107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2035 : run (boxR T) 60 589824 1376256 65536 65536 73728 77824 0x10704021e1e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2036 : run (boxR T) 60 557056 1343488 32768 32768 77824 81920 0x1087024c381087083241e4204c9e01c082432039e02108790093803801e4209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2037 : run (boxR T) 60 557056 1409024 32768 32768 77824 81920 0x21c0902780824209e4210804e702409e020908279e0021e10210827879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2038 : run (boxR T) 60 622592 1376256 32768 65536 77824 81920 0x104c1380701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
