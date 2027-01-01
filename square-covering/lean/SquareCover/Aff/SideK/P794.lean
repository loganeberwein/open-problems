import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2297 : run (boxR T) 60 589824 1966080 65536 131072 106496 114688 0x20c903270e0c81072432041c9c9030e4c093832041c90210270e700c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2298 : run (boxR T) 60 720896 1900544 65536 65536 106496 114688 0xc3903870241c1381087082409e4320241c39e00c39c08243209e0210879021c09078303824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2299 : run (boxR T) 60 720896 2031616 65536 65536 106496 114688 0x7010780409e42108270421e0090279e010210827879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
