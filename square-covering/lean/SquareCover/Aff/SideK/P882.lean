import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2561 : run (boxR T) 60 786432 524288 262144 524288 221184 229376 0x20b009382e03821009c808727021ec201c07bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2562 : run (boxR T) 60 1572864 524288 524288 524288 221184 229376 0xe00701ec009c027bb0c38009c027b007001e1eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2563 : run (boxR T) 60 262144 1572864 262144 524288 221184 229376 0x203b0c13830ee0421c13820c90c38327024ec30e040c39c08301e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2564 : run (boxR T) 60 786432 1572864 262144 524288 221184 229376 0x302e01c38302409ec00e70320c39e0842039c0390c3830e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
