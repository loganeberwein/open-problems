import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3976 : run (boxR T) 60 851968 458752 65536 65536 303104 311296 0x30e0c390c3830e70c10783041e40704e01c139e0c3830e430e0c39c3041e0c107901c1381070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3977 : run (boxR T) 60 983040 393216 65536 131072 303104 311296 0x1070824209e041c2090827908240e039c0e0390c3830e7820908270380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
