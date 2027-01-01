import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2254 : run (boxR T) 60 262144 1310720 262144 262144 98304 106496 0x930824209e08242039c093b041c1078301ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2255 : run (boxR T) 60 262144 1835008 262144 262144 98304 106496 0x1070084209e010879e04c13840c39c1070824e0209082790809304e7b0c83241c381304e10704c13841ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2256 : run (boxR T) 60 786432 1310720 262144 262144 98304 106496 0x13041e0c0e10107801e7b041c138080e409e430e04c39c024c9383201c079041c8107270ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
