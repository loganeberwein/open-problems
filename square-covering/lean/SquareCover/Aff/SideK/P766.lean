import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2215 : run (boxR T) 60 589824 1638400 65536 65536 90112 94208 0x84209e10c2090c804e78038401e1e702409c820908272409320824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2216 : run (boxR T) 60 589824 1638400 65536 65536 94208 98304 0xe1080e7082409e02090c38327908241c138108708132409e70e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2217 : run (boxR T) 60 589824 1769472 65536 65536 90112 98304 0x824209e008790209082780824209e70c810724041c9e001e1c090270e021c3902409c820908270e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
