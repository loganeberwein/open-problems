import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2353 : run (boxR T) 60 1900544 1114112 65536 65536 106496 110592 0x87021e10c3830e4c30e0c393830e130840c39e70c80e430e0c907084039e08430e0c39c10c383279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2354 : run (boxR T) 60 1900544 1114112 65536 65536 110592 114688 0x30e0903830e70430e0c39e0430e0c39c0c382790c810700e4e7030e0c9c0c87808701e404e03830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2355 : run (boxR T) 60 1900544 1245184 65536 65536 106496 114688 0x41c90107270e01c090279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
