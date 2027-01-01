import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4691 : run (boxR T) 60 1638400 1703936 65536 131072 352256 360448 0x1302409e02409c0e0c39038327901c0902780390830e70830e430e04c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4692 : run (boxR T) 60 1769472 1703936 65536 131072 352256 360448 0x30e041c10790409c078090830e702420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4693 : run (boxR T) 60 1638400 1966080 65536 131072 352256 360448 0x20907080e4209e03830e420c39c30e02409c107903830e79041c209027820902703830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
