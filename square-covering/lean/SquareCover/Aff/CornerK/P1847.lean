import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4880 : run (boxR T) 60 1835008 1835008 262144 262144 368640 376832 0x20908270824209e0824209c2090830e7b082409c2039082782090c3830e7082430e0c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4881 : run (boxR T) 60 262144 262144 262144 262144 376832 385024 0x3204c390827038130e4209e0c82430e0c9c210380e7b0c3830e40e039c32090c3830e7830e090c3830e7080e41ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
