import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2347 : run (boxR T) 60 1245184 2031616 65536 65536 106496 114688 0x702090078278021e40700938021e4200939e02100878279e0007879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2348 : run (boxR T) 60 1441792 1703936 131072 131072 106496 114688 0x20c3907081304e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2349 : run (boxR T) 60 1441792 1966080 131072 131072 106496 114688 0x1082701e01c079081304e4c204c13938210c830e70420c39e701c07824204c39070830e41e020c39c0830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
