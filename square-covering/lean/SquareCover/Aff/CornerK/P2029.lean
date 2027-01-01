import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5355 : run (boxR T) 60 1441792 393216 131072 131072 425984 434176 0x13041e041c090790409c102781082704209e708241c209027820907080e4209e41027041e04209c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5356 : run (boxR T) 60 1179648 786432 131072 262144 425984 434176 0x1082704209e01c38070e4320904c07810701e704321e0407201c9c079c2090c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
