import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1955 : run (boxR T) 60 851968 1769472 65536 65536 65536 73728 0x421c13807084209e42108272041c2090279e041c041e101087801e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1956 : run (boxR T) 60 983040 1703936 65536 131072 65536 73728 0x107041e041c1079041c138107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1957 : run (boxR T) 60 917504 1966080 131072 131072 65536 73728 0x107041e041c1079041c1078107041e7001e09010780e78107240c210878041e410702409e010879e041c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
