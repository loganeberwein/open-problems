import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2584 : run (boxR T) 60 1638400 1245184 65536 65536 131072 135168 0x70e0c9030e4c30e0c9383209304e70421304e00c9c0879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2585 : run (boxR T) 60 1638400 1245184 65536 65536 135168 139264 0x32103830e70430e0c39e030e0c9c0c8790c804e7030e09c0780701e400e4e03830e4c320c939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
