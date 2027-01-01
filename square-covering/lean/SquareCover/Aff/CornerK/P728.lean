import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1943 : run (boxR T) 60 884736 1245184 32768 65536 65536 69632 0x10782430841e0079e101070241e0107908421c807084209e78084041e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1944 : run (boxR T) 60 819200 1245184 32768 65536 69632 73728 0x104c13827 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1945 : run (boxR T) 60 884736 1212416 32768 32768 69632 73728 0x902720421c90132704e01c21087801e4107082409e010879c08409c900907279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1946 : run (boxR T) 60 884736 1277952 32768 32768 69632 73728 0x10720107908409c810702409e7203824041e09c107201c901087279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
