import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2331 : run (boxR T) 60 589824 2031616 65536 65536 106496 114688 0x9320824209c900932701e082420c9c1382108270241e420c90832720c8243201c9c139c9 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2332 : run (boxR T) 60 688128 1867776 32768 32768 106496 110592 0x8704c821027024e40c9e0c082420c9e0210827904c138080e409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2333 : run (boxR T) 60 688128 1933312 32768 32768 106496 110592 0x107802409e40e1082708409e0090c8279e001e10210827879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2334 : run (boxR T) 60 753664 1900544 32768 65536 106496 110592 0x10830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
