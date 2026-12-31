import SquareCover.Lines.Check
import SquareCover.Lines.K6789Data
namespace SquareCover.Lines.K6789
/-- One guard bit in every 48-bit digit. -/
def G : Nat := (2 ^ (48 * N) - 1) / (2 ^ 48 - 1) * 2 ^ 47
def Lg : Nat := G + LIM
def T : Tab := ⟨WV, CV, WH, CH, G, Lg⟩
end SquareCover.Lines.K6789
