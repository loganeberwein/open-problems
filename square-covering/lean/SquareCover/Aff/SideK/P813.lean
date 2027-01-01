import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2351 : run (boxR T) 60 1376256 1966080 65536 131072 114688 122880 0x30e04c39070c3830e40e09e01c3843204c39c30e10830e7904c21087813041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2352 : run (boxR T) 60 1507328 1966080 65536 131072 114688 122880 0x30e0830e4c0c393930c3809304e4e00c39c030e782430e030e4c0c3939c02701e090c380c9304e790830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
