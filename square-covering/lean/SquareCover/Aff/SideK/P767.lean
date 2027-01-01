import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2218 : run (boxR T) 60 720896 1703936 65536 131072 90112 98304 0xe09041c210780c387030e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2219 : run (boxR T) 60 655360 1966080 131072 131072 90112 98304 0x107032090c80727803840e0079e4101087870c81072432041c9e00e039041c380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2220 : run (boxR T) 60 917504 1703936 131072 131072 90112 98304 0x132084209c810702409e4090272084209c9c9041c10780824209c90c38090727030e1e70824107041e030e1c0c3879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
