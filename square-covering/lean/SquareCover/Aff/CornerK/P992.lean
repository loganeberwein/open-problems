import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2655 : run (boxR T) 60 1507328 1245184 65536 65536 143360 147456 0x130e0c07930c3830e4e0c383241c2103830e790c870c3824039c210c3830e7810c3830e703209e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2656 : run (boxR T) 60 1441792 1441792 131072 131072 139264 147456 0x32090c87041e0841c1390c840c8721c10781070e7041c107830e430e039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
