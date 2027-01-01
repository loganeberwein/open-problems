import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3204 : run (boxR T) 60 327680 327680 65536 65536 237568 245760 0x2107041e041c10c879041c3813041e704c380701e432041c39e0c3824130841e0c39c070e039038421c2102780701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3205 : run (boxR T) 60 327680 458752 65536 65536 237568 245760 0x20901c3830e7024209e0421c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3206 : run (boxR T) 60 458752 393216 65536 131072 237568 245760 0x10387084301e09e01c0790c1380e42039c1304e01c07903830e7810c382708430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
