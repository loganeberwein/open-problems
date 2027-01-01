import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2323 : run (boxR T) 60 262144 1310720 262144 262144 106496 114688 0xe090380e7041c81070e4320c9e0c380e40e0c39c21080e7b030e4c0c393830e10c3830e70430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2324 : run (boxR T) 60 131072 1835008 131072 262144 106496 114688 0x209320824c9070e084c810724c39024c09382708240393030e4e00c39c030e79e08240e09c0390c380e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
