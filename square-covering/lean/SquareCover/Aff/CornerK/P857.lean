import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2289 : run (boxR T) 60 2031616 1179648 65536 131072 98304 106496 0xe1030e093084e040c39c0c38279c1040c39c103830e780c8701e78021c07830e7030e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2290 : run (boxR T) 60 1966080 1441792 131072 131072 98304 106496 0xe0903870c380e4304e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2291 : run (boxR T) 60 1703936 1703936 131072 131072 98304 106496 0x30e10c870c384e01304e1c10721041c138790c84321c3813041c8410721e70c384c30e138104c138701304e1e42041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
