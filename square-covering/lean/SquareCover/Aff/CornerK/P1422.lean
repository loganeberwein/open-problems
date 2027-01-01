import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3794 : run (boxR T) 60 163840 2031616 32768 65536 286720 290816 0x10380e70c3830e4320c9e040e1c0e0390c830e790c3830e4320c9c107830e0390c832708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3795 : run (boxR T) 60 229376 2031616 32768 65536 286720 290816 0x301e0c3901c0e10c380e7807040e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3796 : run (boxR T) 60 163840 2031616 32768 65536 290816 294912 0xe0390c3830e70c83241e038430e0c39c30e0c390c832790c83241c1078320c3907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
