import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1923 : run (boxR T) 60 491520 1212416 32768 32768 69632 73728 0x804e409e021080e7904c80241e7009032724e040421e1c20908272084209c10790830e409c820904c82704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1924 : run (boxR T) 60 491520 1277952 32768 32768 69632 73728 0x84209e1020901c8278021e7041c820908272410720824209c9e0210827041e010790824209c1078087041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
