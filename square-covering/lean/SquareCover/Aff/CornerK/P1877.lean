import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4957 : run (boxR T) 60 1245184 1966080 65536 131072 376832 385024 0x30409e0409c2039080e79041c09027809027080e42039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4958 : run (boxR T) 60 1441792 1835008 131072 262144 376832 385024 0x2090827038301e40e0c1079e08240701e0c39c0e0c10790c383041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4959 : run (boxR T) 60 1638400 1114112 65536 65536 376832 380928 0x20c39021c2102783041e701c107830209e42090827041e03824209c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
