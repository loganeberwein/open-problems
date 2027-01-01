import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3591 : run (boxR T) 60 327680 1769472 65536 65536 270336 278528 0x2090c380e70c087830e40870824209e0c20908279e0824209c0e0390c082783021e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3592 : run (boxR T) 60 458752 1703936 65536 131072 270336 278528 0x10704209e01c10879084209c0e090c380e78108708240e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3593 : run (boxR T) 60 393216 1966080 131072 131072 270336 278528 0x1070e01c0790c107810701e7041c10827807041e41082708240e039e041c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
