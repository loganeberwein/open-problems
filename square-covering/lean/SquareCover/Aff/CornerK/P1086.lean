import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2910 : run (boxR T) 60 851968 983040 65536 65536 180224 188416 0x902708240e0c39e03832401e041c9c2108279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2911 : run (boxR T) 60 983040 917504 65536 131072 180224 188416 0x80e70321e01c0900e79041c20c3902780e0c139304c078027040e0c9e40c03939e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2912 : run (boxR T) 60 1310720 262144 262144 262144 180224 188416 0x10704e0209c3b041c2090827810702409ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
