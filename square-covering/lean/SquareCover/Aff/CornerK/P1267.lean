import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3386 : run (boxR T) 60 327680 1376256 65536 65536 253952 258048 0x108708241e041c2107908241c1382107041e704c810724209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3387 : run (boxR T) 60 327680 1376256 65536 65536 258048 262144 0x2090827082409e04209c20908279082409c3820908727081324209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3388 : run (boxR T) 60 327680 1507328 65536 65536 253952 258048 0x1e007901c107807041e7041c20908781070841e42090704e0841c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
