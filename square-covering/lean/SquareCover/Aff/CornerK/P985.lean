import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2639 : run (boxR T) 60 1769472 851968 65536 65536 139264 147456 0xe100e70240e0c139e024304e0c00e79c0e0c090279009c080e780c383270243209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2640 : run (boxR T) 60 1769472 983040 65536 65536 139264 147456 0x1302409e02409c0e0c090279038302409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2641 : run (boxR T) 60 1966080 786432 131072 262144 139264 147456 0x30e09038304e7038304e4130241e0841c1080e79e041c20c39080e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
