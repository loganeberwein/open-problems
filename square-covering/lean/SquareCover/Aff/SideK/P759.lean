import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2193 : run (boxR T) 60 1966080 262144 131072 262144 90112 98304 0x1304e0830e4c20c3939304c093820c3930830e4e4e0c3830e4c30e0c393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2194 : run (boxR T) 60 1703936 655360 131072 131072 90112 98304 0x30e0c3903827084c090781303824e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2195 : run (boxR T) 60 1605632 851968 32768 65536 90112 94208 0x1302409e01c0790093830e70c810c870e4041c39e0c382430e0c39c304321e0c3904c3210781304e790c0c907813024e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
