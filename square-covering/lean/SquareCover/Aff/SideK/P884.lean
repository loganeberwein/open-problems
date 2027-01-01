import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2569 : run (boxR T) 60 262144 1572864 262144 524288 229376 237568 0xe03b0c078302409ee04209c087832090c83270420c9ec2108702409e0841c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2570 : run (boxR T) 60 786432 1572864 262144 524288 229376 237568 0x30e0c07830ec30209e02409c0e0c90380e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2571 : run (boxR T) 60 1572864 1572864 524288 524288 229376 237568 0x230e0cb02c3823038ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
