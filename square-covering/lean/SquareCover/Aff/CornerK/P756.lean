import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2018 : run (boxR T) 60 491520 1245184 32768 65536 73728 77824 0x93204c382420c9c90813270e0840e039c090c82780824209e420139027024e021c32090813279c904c82041c13902727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2019 : run (boxR T) 60 458752 1245184 65536 65536 77824 81920 0x10701e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2020 : run (boxR T) 60 327680 1441792 65536 131072 73728 81920 0x824320c9e02090827901087801e404e0c210279c107201c90130e780c83241072041c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2021 : run (boxR T) 60 425984 1376256 32768 65536 73728 77824 0x3 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
