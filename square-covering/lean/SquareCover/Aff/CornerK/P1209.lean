import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3237 : run (boxR T) 60 65536 1441792 65536 131072 237568 245760 0x30e0241c390c381070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3238 : run (boxR T) 60 196608 1376256 65536 65536 237568 245760 0x320c90827041e0241c382090827024e4130e0241c39c20c9083279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3239 : run (boxR T) 60 196608 1507328 65536 65536 237568 245760 0x30e0c390c3813270c8241e0c07801e4102704e041c10279c32041c390813279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
