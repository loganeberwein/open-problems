import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2014 : run (boxR T) 60 131072 1441792 131072 131072 73728 81920 0xe0900c39c030e78301e701c10783041e41030e7040c39e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2015 : run (boxR T) 60 327680 1179648 65536 131072 73728 81920 0x2090827041e00938082409e42039c041c907908241c138209027041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2016 : run (boxR T) 60 458752 1114112 65536 65536 73728 81920 0x304e03240c9c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2017 : run (boxR T) 60 425984 1245184 32768 65536 73728 77824 0x107 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
