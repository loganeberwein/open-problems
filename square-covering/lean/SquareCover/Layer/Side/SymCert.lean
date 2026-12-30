import SquareCover.Layer.Side.SymCert.P_h
import SquareCover.Layer.Side.SymCert.P_s1
import SquareCover.Layer.Side.SymCert.P_s2
import SquareCover.Layer.Side.SymCert.P_s3
import SquareCover.Layer.Side.SymCert.P_a0
import SquareCover.Layer.Side.SymCert.P_a1
import SquareCover.Layer.Side.SymCert.P_b0
import SquareCover.Layer.Side.SymCert.P_b1
import SquareCover.Layer.Side.SymCert.P_b2
import SquareCover.Layer.Side.SymCert.P_b3
import SquareCover.Layer.Side.SymCert.P_c0
import SquareCover.Layer.Side.SymCert.P_c1
import SquareCover.Layer.Side.SymCert.P_c2
import SquareCover.Layer.Side.SymCert.P_c3

/-! The symbolic check for the tilts `0 < tan(θ/2) ≤ 1/50`, assembled from kernel-checked pieces. -/

namespace SquareCover.Layer.Side

theorem check_angleSym : check rfOps angleSym = true := by
  refine check_of_pieces SymCert.h fun k hk => ?_
  match k, hk with
  | 0, _ =>
    exact strip0_of_pieces SymCert.a0 SymCert.a1 SymCert.b0 SymCert.b1 SymCert.b2 SymCert.b3
      SymCert.c0 SymCert.c1 SymCert.c2 SymCert.c3
  | 1, _ => exact SymCert.s1
  | 2, _ => exact SymCert.s2
  | 3, _ => exact SymCert.s3

end SquareCover.Layer.Side
