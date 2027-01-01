import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3602 : run (boxR T) 60 655360 1835008 131072 262144 270336 278528 0x2090c07830e701c07801e4107041e01c1079e01c1078301e410704e0409c10279c1070e041c10790c107821301e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3603 : run (boxR T) 60 851968 1703936 65536 131072 270336 278528 0xc90832701e024070e00c9c079c0879024209c1027830e083241c10790c3820c907041e70832420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
