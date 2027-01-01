import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2328 : run (boxR T) 60 786432 1310720 262144 262144 106496 114688 0x1070840e09e041c130e0107908327b08130e43209c1380c93041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2329 : run (boxR T) 60 655360 1703936 131072 131072 106496 114688 0x2039027083241e040e1c0930e021c20c3907908130e790c8107024e708130e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2330 : run (boxR T) 60 589824 1900544 65536 65536 106496 114688 0x4c393030e4e0324c832041c90c810727240c810724024c9c39c030e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
