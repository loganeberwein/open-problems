import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2099 : run (boxR T) 60 851968 1376256 65536 65536 73728 81920 0x10c3830e70430e0c39e007201079041c82724010724041c9c9c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2100 : run (boxR T) 60 851968 1507328 65536 65536 73728 81920 0x107041e0824209c82108702409e4090327203824209c9c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2101 : run (boxR T) 60 983040 1376256 65536 65536 73728 77824 0x7021c04e0901c8041e78084209e42103827041c83041e4090272041c9e001e090108780e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
