import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5431 : run (boxR T) 60 917504 393216 131072 131072 434176 442368 0x70e0c3904209c107820c90827009e70c3830e40870e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5432 : run (boxR T) 60 786432 786432 262144 262144 434176 442368 0x108270824209e0824209c2090380e7b0824209c209082780e0390c3830e70c3830e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
