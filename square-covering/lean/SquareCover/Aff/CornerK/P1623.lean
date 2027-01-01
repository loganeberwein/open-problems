import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4300 : run (boxR T) 60 589824 1769472 65536 65536 319488 327680 0x1e090c138041e7041c107807041e4132041c39e082401e09c07041e0079041c138107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4301 : run (boxR T) 60 720896 1703936 65536 131072 319488 327680 0x107041e0c1079040e1c0e0390c3830e7810708430e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4302 : run (boxR T) 60 589824 1966080 65536 131072 319488 327680 0x30e0908270c3830e4209e0824209c209082790824209c209007801e78108708240e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
