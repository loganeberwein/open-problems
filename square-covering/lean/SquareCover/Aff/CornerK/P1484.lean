import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3946 : run (boxR T) 60 1507328 1703936 65536 131072 294912 303104 0x2090c8270824209e041c0e09087901c380e41070e0c079c2090c83278108708430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3947 : run (boxR T) 60 1376256 1966080 65536 131072 294912 303104 0x90c8327009e0c81070e4090270e082432039c0279c090832790241c093832041c209390c81070e70c8130e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
