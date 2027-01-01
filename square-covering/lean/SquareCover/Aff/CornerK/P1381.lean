import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3691 : run (boxR T) 60 327680 1638400 65536 65536 282624 286720 0xe0390c3830e70c832409e040e039c320c90827908241c13820c9082704e7041c3809070e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3692 : run (boxR T) 60 327680 1769472 65536 65536 278528 282624 0xe0390c07830e701c0e10c83278304209e40e0390827082409e043209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
