import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1862 : run (boxR T) 60 851968 131072 65536 131072 65536 73728 0x9303241e0c38409c10279009c082780830e702039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1863 : run (boxR T) 60 983040 131072 65536 131072 65536 73728 0x7201c079082704e0c07830e420139c070e01c39081327903242024c9c02780e0904c093813084e703242024c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1864 : run (boxR T) 60 851968 393216 65536 131072 65536 73728 0x107041e041c10790c38107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
