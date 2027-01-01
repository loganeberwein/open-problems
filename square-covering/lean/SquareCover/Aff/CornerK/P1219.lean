import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3263 : run (boxR T) 60 131072 393216 131072 131072 245760 253952 0x90700e41e0420c39c10830e790c38107024e70830e41c20c39027810830e708430e0c39e430e0241c09079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3264 : run (boxR T) 60 327680 131072 65536 131072 245760 253952 0x1070e0832420c9c09079041c3820c9027041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
