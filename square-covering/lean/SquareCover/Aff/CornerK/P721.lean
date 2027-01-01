import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1925 : run (boxR T) 60 327680 1441792 65536 131072 65536 73728 0x824209e0c209082790320c9041c80727830824070e01c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1926 : run (boxR T) 60 458752 1376256 65536 65536 65536 69632 0x101008787870c8243201c9c80e1038041e70824209e432041c90c810727208041e407201079c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1927 : run (boxR T) 60 425984 1376256 32768 65536 69632 73728 0x824209c9009327 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
