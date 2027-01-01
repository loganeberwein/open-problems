import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4674 : run (boxR T) 60 1376256 1441792 65536 131072 352256 360448 0x20c90c38270830e430e039e08421c0e0908790c3832430e0c39c30e090c8278209082708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4675 : run (boxR T) 60 1507328 1376256 65536 65536 352256 360448 0x203903830e70c3830e430e0c39e0c3832430e0c39c32090c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4676 : run (boxR T) 60 1507328 1507328 65536 65536 352256 360448 0xe0c079080e70c3830e4130e0c39e04c382430e09c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
