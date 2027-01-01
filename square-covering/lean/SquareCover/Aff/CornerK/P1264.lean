import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3380 : run (boxR T) 60 131072 1441792 131072 131072 253952 262144 0x204c9082708241e04c810724209c090790841c10780907041e7041c1381070e4130e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3381 : run (boxR T) 60 327680 1179648 65536 131072 253952 262144 0x2090827082409e04c810724209c20908279084320c9c102780c90c82704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
