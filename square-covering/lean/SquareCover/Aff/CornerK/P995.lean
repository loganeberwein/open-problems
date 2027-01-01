import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2662 : run (boxR T) 60 1638400 1114112 65536 65536 139264 147456 0x20c1079083041e70c10781070e430409e041c39e041c210878210870e410708421e08421c39c32090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2663 : run (boxR T) 60 1605632 1245184 32768 65536 139264 143360 0x701e01c3930c8240c39e0c840e0c39c10c3832790c87 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2664 : run (boxR T) 60 1671168 1245184 32768 65536 139264 143360 0x39070c138301e4e0c0780870e4c070e0c900e79041c10878210870e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
