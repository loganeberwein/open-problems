import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2435 : run (boxR T) 60 2064384 1245184 32768 65536 118784 122880 0x700e1e0c903830e4c3024e024c100e7938304039e0430e0c39c0c38327907040e0c39c0c87808701e4003939e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2436 : run (boxR T) 60 1900544 1441792 65536 131072 114688 122880 0x1070e04c39041c38327 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
