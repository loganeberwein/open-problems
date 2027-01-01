import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2226 : run (boxR T) 60 1114112 1769472 65536 65536 90112 98304 0x41c20902780421e42108272041c20908279e001e101087801e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2227 : run (boxR T) 60 1245184 1703936 65536 131072 90112 98304 0x901c0780c38727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2228 : run (boxR T) 60 1179648 1966080 131072 131072 90112 98304 0x20902702108780e400782430421e0079e09e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2229 : run (boxR T) 60 1441792 1835008 131072 262144 90112 98304 0x41c90107270421e083240701e0430e1c9c30e090c38409c30e10278030e1e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
