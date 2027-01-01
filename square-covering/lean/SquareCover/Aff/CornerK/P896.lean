import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2397 : run (boxR T) 60 262144 1310720 262144 262144 114688 122880 0x4e01390380e704c8107241e0380e4209c093b041c38203930c3830e40c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2398 : run (boxR T) 60 131072 1835008 131072 262144 114688 122880 0x30e04c9070c841e024c382093241c30e1027904c383270c384c30e138027009e4209e0c82420c39c210c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
