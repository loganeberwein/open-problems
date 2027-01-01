import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3706 : run (boxR T) 60 655360 1966080 131072 131072 278528 286720 0x7041e0c079041c107807041e7041c138107041e430e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3707 : run (boxR T) 60 917504 1703936 131072 131072 278528 286720 0x7202420c9c0939024c1382039027024e701c107810701e410704e0409c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3708 : run (boxR T) 60 917504 1966080 131072 131072 278528 286720 0x72041c39041c38210c830e7009e70c3824301e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
