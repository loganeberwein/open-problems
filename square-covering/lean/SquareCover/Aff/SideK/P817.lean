import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2361 : run (boxR T) 60 1638400 2031616 65536 65536 114688 118784 0x101304e7009c0782404c139e0c0879080c393030e4e704204c139c108130e7808701e420830e4c20c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2362 : run (boxR T) 60 1638400 2031616 65536 65536 118784 122880 0x93024e4c04c13939303204c13930830e4e4e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
