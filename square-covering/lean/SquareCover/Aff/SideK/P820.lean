import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2368 : run (boxR T) 60 262144 524288 262144 524288 122880 131072 0x2090c82701e0c13b01c0e0079021c1078041e7810387024c0938209070824e4320c9ee0409c0780ec20907024e0c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2369 : run (boxR T) 60 786432 524288 262144 524288 122880 131072 0x30e0c90270c84e0321c3b04039c20903830e7808241ee024c20938301ec30e0c3930c830e420c39e041c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
