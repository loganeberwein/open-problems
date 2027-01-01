import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2933 : run (boxR T) 60 1441792 1310720 131072 262144 180224 188416 0x30e0c39080e70c3830e40139e02430e0c39c0390c0780727b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2934 : run (boxR T) 60 1310720 1835008 262144 262144 180224 188416 0x70824209e0824209c209027b082409c1027810702409ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2935 : run (boxR T) 60 1835008 1572864 262144 524288 180224 188416 0x7041e04209c210380e7b04209c38090701ee0421c10782090700e4039ec130380e4209e0c383240e09c32090c3830e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
