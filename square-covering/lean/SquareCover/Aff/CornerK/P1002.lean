import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2679 : run (boxR T) 60 1638400 2031616 65536 65536 139264 147456 0x20c3908301e70c090278210870e43024209e0840e1c079e041c0e1038780870e4107038404e1e08421c39c3210c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2680 : run (boxR T) 60 1769472 1966080 65536 131072 139264 147456 0x1070824209e080e42039c0e0c090279038302409e79041c209082782039080e7038300e4039e40e0c090279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
