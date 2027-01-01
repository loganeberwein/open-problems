import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2146 : run (boxR T) 60 1441792 1835008 131072 262144 81920 90112 0x3010724041c9e090c041c9010727827080902724202409c9e0c041c90107278243010724041c9e09c202409c9080902727b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2147 : run (boxR T) 60 1703936 1310720 131072 262144 81920 90112 0x1304e700c39e09080c393030e4e700c139c01304e78240e030e4c0c3939e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
