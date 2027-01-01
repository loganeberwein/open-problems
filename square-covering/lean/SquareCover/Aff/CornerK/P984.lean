import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2637 : run (boxR T) 60 1638400 851968 65536 65536 143360 147456 0x20c107904c027800e70430e0c079e70c0902781070e403830e70243009e009c0c879e0407021e1c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2638 : run (boxR T) 60 1638400 983040 65536 65536 139264 147456 0x20c1079083041e70c0902781070e4302409e041c39e041c210878210870e410708421e08421c39c32090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
