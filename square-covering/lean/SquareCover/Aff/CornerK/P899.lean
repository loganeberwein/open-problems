import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2405 : run (boxR T) 60 589824 1966080 65536 131072 114688 122880 0x30e0c3930c3830e4e0c3840c39c30e1030e7903830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2406 : run (boxR T) 60 720896 1900544 65536 65536 114688 122880 0x20c9070e0138041e42039c2024c90279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2407 : run (boxR T) 60 688128 1998848 32768 32768 114688 118784 0x204c907201c093803824209e4320c139c08409c939 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
