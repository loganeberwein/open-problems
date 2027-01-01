import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3201 : run (boxR T) 60 327680 65536 65536 65536 237568 245760 0x1070e0107904c38041e70832420c9e08421c3041e0390c380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3202 : run (boxR T) 60 327680 196608 65536 65536 237568 245760 0x1070e0c1079041c38041e7081070e420c39e0c38304e4209c3041e04c09390c10780e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3203 : run (boxR T) 60 458752 131072 65536 131072 237568 245760 0x10703824209e0241c20c39079041c2108783041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
