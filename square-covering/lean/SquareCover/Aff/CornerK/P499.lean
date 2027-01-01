import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1332 : run (boxS T true true) 60 2949120 5898240 589824 1179648 32768 40960 0x209082720824209cb0e0824209c82090870ec0c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1333 : run (boxS T true true) 60 4128768 5898240 589824 1179648 32768 40960 0x30824209c8209082702409ee00278308242039ec209082702409e0824c2090827bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1334 : run (boxS T true true) 60 2949120 7667712 589824 589824 32768 40960 0x209082704e0824209cb0c38e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
