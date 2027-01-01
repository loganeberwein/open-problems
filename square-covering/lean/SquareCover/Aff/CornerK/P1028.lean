import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2749 : run (boxR T) 60 1966080 1835008 131072 262144 147456 155648 0x2090830e7080e420c39e0c380701e4107041e02420c39c090830e79c30e01c079041c078090830e702420c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2750 : run (boxR T) 60 262144 262144 262144 262144 155648 163840 0xc39070830e4209e0824209c2090827b08241c20902781304ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
