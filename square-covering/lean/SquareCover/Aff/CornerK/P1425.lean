import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3803 : run (boxR T) 60 360448 1769472 32768 65536 290816 294912 0x1070380e430e0c39e01c210c380e790c380e430e0c39c320c90780e0390c3830e70c3830e40c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3804 : run (boxR T) 60 458752 1638400 65536 65536 286720 290816 0xe0390c380e701c0e10c380e783040e039e40e03908270c3830e409e042039c30e0c39083279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
