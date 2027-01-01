import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2306 : run (boxR T) 60 1703936 262144 131072 262144 106496 114688 0xc9080727080930824e40e09e08324320c39c027832009c904c38209304e70320c39e4204c9c070209e009c07903827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2307 : run (boxR T) 60 1900544 65536 65536 65536 106496 114688 0xc903270e041c090279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2308 : run (boxR T) 60 1900544 196608 65536 65536 106496 110592 0xc3830e7030e0c39e030e0c39c0c3830e79070320c39c02780c3830e70320c39e42039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
