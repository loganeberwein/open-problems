import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5439 : run (boxR T) 60 1441792 393216 131072 131072 434176 442368 0x1304e04c107901c07807041e7041c209078090708241e407041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5440 : run (boxR T) 60 1179648 786432 131072 262144 434176 442368 0x102704209e021c830e420c90380e7084209e0c380724130e04c1079c0c807279c209021c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
