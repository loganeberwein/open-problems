import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4710 : run (boxR T) 60 917504 786432 131072 262144 360448 368640 0x1070e041c39041c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c0790c38301e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4711 : run (boxR T) 60 1179648 262144 131072 262144 360448 368640 0x209087041e041c1079041c1381070e704c3830e430e0c39e04c3830e407021e0209c39c30e0c90c38327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
