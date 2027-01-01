import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4497 : run (boxR T) 60 1900544 1441792 65536 131072 335872 344064 0x209082703830e420c39e0c83240e0c9c0e10c3830e790409c2039080e7820908270c82421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4498 : run (boxR T) 60 2031616 1441792 65536 131072 335872 344064 0x70241e024c20390790c3830409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4499 : run (boxR T) 60 1638400 1703936 65536 131072 335872 344064 0x30e0908708241e041c107904c381070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
