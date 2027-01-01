import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3728 : run (boxR T) 60 1835008 1835008 262144 262144 278528 286720 0x382708243209e0c3830e4130e0c39c0e0901c3830e7b080e4209c1304e0c079082782090c38270843209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3729 : run (boxR T) 60 262144 262144 262144 262144 286720 294912 0x10704e041c3904c078304e70c3830e430e0c39e0c38130e430e0c39c30e0c90827b0c383243209c20907820907041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
