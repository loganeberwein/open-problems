import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2260 : run (boxR T) 60 131072 1835008 131072 262144 98304 106496 0x107204c90720c8324320c9c9082708240e09e04c1382420c39c1304e0c07908304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2261 : run (boxR T) 60 393216 1703936 131072 131072 98304 106496 0x1304e09030e704209c20c90827808243209e4209082704e082421c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2262 : run (boxR T) 60 393216 1966080 131072 131072 98304 106496 0x108700e0390380e7800e09e403824209e020908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
