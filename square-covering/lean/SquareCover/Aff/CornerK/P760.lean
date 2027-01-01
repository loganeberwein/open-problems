import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2029 : run (boxR T) 60 458752 1638400 65536 65536 73728 81920 0x2090827041e01c0902790c8243201c9c821080e702409e72020908278021e40824209e02108279c1072041c90107279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2030 : run (boxR T) 60 458752 1769472 65536 65536 73728 81920 0x41e021082790421c10780824209e70324e08408421e1c1072041c9041c8107279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
