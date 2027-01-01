import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4571 : run (boxR T) 60 851968 1769472 65536 65536 344064 352256 0x90c830e7007824082704209e021c20908279e0830e4301e0c39c20c3901c0c3827813021e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4572 : run (boxR T) 60 983040 1703936 65536 131072 344064 352256 0x9082708240e0c39e0830e430e09c20c390c382790c38304e430e09c0701e04c1390c210878301e7820908270380e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
