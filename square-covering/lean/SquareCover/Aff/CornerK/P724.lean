import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1933 : run (boxR T) 60 458752 1638400 65536 65536 65536 73728 0x1070824209c3821087041e4209082720824209c1079e041c02409e0210827901c10780824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1934 : run (boxR T) 60 458752 1769472 65536 65536 65536 73728 0x3021c38041e42108270e01079e0c041e10090278021e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
