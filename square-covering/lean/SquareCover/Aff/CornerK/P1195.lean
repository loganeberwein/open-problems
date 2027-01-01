import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3198 : run (boxR T) 60 196608 131072 65536 131072 237568 245760 0x9027041e0c8090704e432041c39c20c3908327902409c13832041c390c81070e702409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3199 : run (boxR T) 60 65536 393216 65536 131072 237568 245760 0x7041e0c0790c3824039c30e090830e7810c38270430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3200 : run (boxR T) 60 196608 393216 65536 131072 237568 245760 0x10701e0409c079082409c30e1027820c901c38070e70430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
