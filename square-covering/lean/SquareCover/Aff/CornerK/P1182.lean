import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3165 : run (boxR T) 60 655360 655360 131072 131072 229376 237568 0x2090380e70c83241e08240e09c1390c83241c0878320930e7021c2090827830824209e420908270824e084209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3166 : run (boxR T) 60 655360 917504 131072 131072 229376 237568 0x209e0c08279009c0e090827830824209e7038243209c107820908270e4107021e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
