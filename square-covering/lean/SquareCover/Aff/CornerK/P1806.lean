import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4776 : run (boxR T) 60 1376256 1638400 65536 65536 360448 368640 0xe039080e70c10781070e43041e041c39e0c3830e430e0c9c30e090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4777 : run (boxR T) 60 1376256 1769472 65536 65536 360448 368640 0xe0c13903830e7041c090278107041e4302409e041c39e04c107830e4304e0c39c30e0c90c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4778 : run (boxR T) 60 1507328 1703936 65536 131072 360448 368640 0x1302409e02409c0e0c3903830e790c09078107080e42039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
