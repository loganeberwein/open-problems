import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3576 : run (boxR T) 60 65536 1638400 65536 65536 270336 278528 0x30e0c90827082421e0c8324209c209079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3577 : run (boxR T) 60 65536 1769472 65536 65536 270336 278528 0x908270824209e0824209c2093908241c3820930e70c3830e43209e0824209c2093820908270e42130e0c39c320c908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
