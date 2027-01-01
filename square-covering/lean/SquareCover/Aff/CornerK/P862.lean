import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2301 : run (boxR T) 60 1441792 262144 131072 262144 106496 114688 0x93024e0824c20c3939041c8301e704c13820c3930830e4e4e0409c8108270409e40930e0841c39c0c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2302 : run (boxR T) 60 1179648 786432 131072 262144 106496 114688 0x1030e70430e0c39e030e09c08790703209c0780701e400e4c0e0c939e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
