import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4753 : run (boxR T) 60 983040 1703936 65536 131072 360448 368640 0x870380e4209e01c1080e7908324320c39c20902780e0390241c380e1027041e70c3830e420c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4754 : run (boxR T) 60 917504 1966080 131072 131072 360448 368640 0x30e0c390c3830e7041c10078783041e410c380e70c3830e4320c39e00e1c0e10c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
