import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4658 : run (boxR T) 60 720896 1966080 65536 131072 352256 360448 0x10700784130e0c39e041c10380e790c380e430e0c39c320c390780e10c3830e70c3830e420c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4659 : run (boxR T) 60 851968 1638400 65536 65536 352256 360448 0x32041c1390c830e708240e0c39e0409c13810830e7082420c9e40907041e08241c1079c30e0241c3901c0781070241e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
