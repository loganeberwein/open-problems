import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2586 : run (boxR T) 60 262144 1572864 262144 524288 253952 262144 0x20c07b01c1078108270ee00e039c2090c82780e0c39082708241ec1320420c9c07bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2587 : run (boxR T) 60 786432 1572864 262144 524288 253952 262144 0x203b0c38301ee0c380ec0702409e0c09027bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2588 : run (boxR T) 60 1572864 1572864 524288 524288 253952 262144 0x230e0c3b02c0b830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2589 : run (boxR T) 60 524288 524288 524288 524288 262144 270336 0x301e0c107b021c1027803902704ee0c10783041ec30e0cbb01c138132c30e03b8230ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
