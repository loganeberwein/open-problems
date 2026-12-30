import SquareCover.Layer.Side.Sym

namespace SquareCover.Layer.Side.SymCert

set_option maxRecDepth 100000 in
theorem c2 : pC 7 6 = true := by decide +kernel

end SquareCover.Layer.Side.SymCert
