import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3535 : run (boxR T) 60 589824 851968 65536 65536 270336 278528 0x70824209e02409c209087904c380930e70c3830e4209e0824209c2093820908270824e420930e0824c39c30e0c39083279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3536 : run (boxR T) 60 557056 983040 32768 65536 270336 274432 0x108270c3830e4320c9e038240e039c30e0c90c87903830e421c138320c90704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
