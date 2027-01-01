import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2565 : run (boxR T) 60 1572864 1572864 524288 524288 221184 229376 0x30e0c3b032c38230380eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2566 : run (boxR T) 60 262144 524288 262144 524288 229376 237568 0x9304e03b0241c0e0c9080e78107041ee03807009ec102702409e0c382420c139c30e09010704e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2567 : run (boxR T) 60 786432 524288 262144 524288 229376 237568 0x20b0382e0c08278084e039082703824320c139ec20c84c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2568 : run (boxR T) 60 1572864 524288 524288 524288 229376 237568 0x30e0830ec20c3bb0c3820c3b0830eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
