import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2534 : run (boxR T) 60 262144 262144 262144 262144 131072 139264 0x30e0c3903830e70c38420c39e041c210827b082420c9c10827810704ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2535 : run (boxR T) 60 262144 786432 262144 262144 131072 139264 0x30e0c39038130e70c38430e0c39e01c07b030e0c39c2090c3830e78108270832409ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2536 : run (boxR T) 60 786432 262144 262144 262144 131072 139264 0xc3930c3830e4e0c0827b0c3830e4209c30e0c3938209082701ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
