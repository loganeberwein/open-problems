import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2043 : run (boxR T) 60 983040 1245184 65536 65536 73728 81920 0x201390870013932409e0841c304e007900e7010872404c9e0070409e01079041c1380708421e7901381308304e41e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2044 : run (boxR T) 60 851968 1376256 65536 65536 73728 81920 0x10c1380701e704130e01c39e00720079041c82724010724041c9c9c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
