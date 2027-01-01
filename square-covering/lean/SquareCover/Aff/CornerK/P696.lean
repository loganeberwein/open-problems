import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1859 : run (boxR T) 60 720896 131072 65536 131072 65536 73728 0x2107040e039e04209c0380e7902039c21038301e780c3830e7030e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1860 : run (boxR T) 60 589824 393216 65536 131072 65536 73728 0x41e010790c3804e704c81072404c9e041c107041e01c1079041c8107041e79080e4209c3804e10870c810704e420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1861 : run (boxR T) 60 720896 393216 65536 131072 65536 73728 0x107041e041c10790c07810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
