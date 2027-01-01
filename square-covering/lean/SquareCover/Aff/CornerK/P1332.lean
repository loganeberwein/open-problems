import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3571 : run (boxR T) 60 327680 1507328 65536 65536 270336 274432 0x2090827082409e0209c20908279082409c3820908270e70c09082780930824209e42090827082421e0824209c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3572 : run (boxR T) 60 327680 1507328 65536 65536 274432 278528 0x20908270e0824209c2093904c3820930e70c0827830209e408270824209e0209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
