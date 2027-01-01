import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2398 : run (boxR T) 60 1835008 1835008 262144 262144 122880 131072 0x1c100278790041e70070e4e080703840e1e42041c0e103879c20c908270e0c907b030e41c0c0790878070841ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2399 : run (boxR T) 60 262144 524288 262144 524288 131072 139264 0x10832701e0c3b01c0e039041c078082701e78108270c81324209ee041c380ec130e0cbb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
