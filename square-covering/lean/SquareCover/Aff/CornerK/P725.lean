import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1935 : run (boxR T) 60 393216 1966080 131072 131072 65536 73728 0x84041e1e100e01079038041e780401e1e70824209c832090c8072724209320c8107242041c9c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1936 : run (boxR T) 60 589824 1179648 65536 131072 65536 73728 0x104c138270410704e0079e041c1087901304e41c04c13901078780701e0901304e701c0780e404c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
