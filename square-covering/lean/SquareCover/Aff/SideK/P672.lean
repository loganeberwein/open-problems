import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1935 : run (boxR T) 60 393216 917504 131072 131072 65536 73728 0x20903272041c380241e430e04c39c1390072041c1079041c810704e7270824209c820908270241e420908272082420c9c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1936 : run (boxR T) 60 589824 131072 65536 131072 65536 73728 0xc3830e7030e0c39e030e0c39c0c3830e7900701e01c079c07801c0780701e7040720209c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
