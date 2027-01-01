import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4622 : run (boxR T) 60 1376256 655360 65536 131072 352256 360448 0x30e0c390c3830e70c383243209e0c824209c20908790c383243209c2090827820908270841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4623 : run (boxR T) 60 1507328 589824 65536 65536 352256 360448 0xe0c390830e70c3830e430e0c39e0c3830e430e0c9c32090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4624 : run (boxR T) 60 1507328 720896 65536 65536 352256 360448 0xe0c13903830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
