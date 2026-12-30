import SquareCover.Layer.Side.Data.S0
import SquareCover.Layer.Side.Data.S1
import SquareCover.Layer.Side.Data.S2
import SquareCover.Layer.Side.Data.S3
import SquareCover.Layer.Side.Data.S4
import SquareCover.Layer.Side.Data.S5
import SquareCover.Layer.Side.Data.S6
import SquareCover.Layer.Side.Data.S7
import SquareCover.Layer.Side.Data.S8
import SquareCover.Layer.Side.Data.S9
import SquareCover.Layer.Side.Data.S10
import SquareCover.Layer.Side.Data.S11
import SquareCover.Layer.Side.Data.S12
import SquareCover.Layer.Side.Data.S13
import SquareCover.Layer.Side.Data.S14
import SquareCover.Layer.Side.Data.S15
import SquareCover.Layer.Side.Data.S16
import SquareCover.Layer.Side.Data.S17
import SquareCover.Layer.Side.Data.S18
import SquareCover.Layer.Side.Data.S19
import SquareCover.Layer.Side.Data.S20
import SquareCover.Layer.Side.Data.S21
import SquareCover.Layer.Side.Data.S22
import SquareCover.Layer.Side.Data.S23
import SquareCover.Layer.Side.Data.S24
import SquareCover.Layer.Side.Data.S25
import SquareCover.Layer.Side.Data.S26
import SquareCover.Layer.Side.Data.S27
import SquareCover.Layer.Side.Data.S28
import SquareCover.Layer.Side.Data.S29
import SquareCover.Layer.Side.Data.S30
import SquareCover.Layer.Side.Data.S31
import SquareCover.Layer.Side.Data.S32
import SquareCover.Layer.Side.Data.S33
import SquareCover.Layer.Side.Data.S34
import SquareCover.Layer.Side.Data.S35
import SquareCover.Layer.Side.Data.S36
import SquareCover.Layer.Side.Data.S37
import SquareCover.Layer.Side.Data.S38
import SquareCover.Layer.Side.Data.S39
import SquareCover.Layer.Side.Data.S40
import SquareCover.Layer.Side.Data.S41
import SquareCover.Layer.Side.Data.S42
import SquareCover.Layer.Side.Data.S43
import SquareCover.Layer.Side.Data.S44
import SquareCover.Layer.Side.Data.S45
import SquareCover.Layer.Side.Data.S46
import SquareCover.Layer.Side.Data.S47
import SquareCover.Layer.Side.Data.S48
import SquareCover.Layer.Side.Data.S49
import SquareCover.Layer.Side.Data.S50
import SquareCover.Layer.Side.Data.S51
import SquareCover.Layer.Side.Data.S52
import SquareCover.Layer.Side.Data.S53
import SquareCover.Layer.Side.Data.S54
import SquareCover.Layer.Side.Data.S55
import SquareCover.Layer.Side.Data.S56
import SquareCover.Layer.Side.Data.S57
import SquareCover.Layer.Side.Data.S58
import SquareCover.Layer.Side.Data.S59
import SquareCover.Layer.Side.Data.S60
import SquareCover.Layer.Side.Data.S61
import SquareCover.Layer.Side.Data.S62
import SquareCover.Layer.Side.Data.S63
import SquareCover.Layer.Side.Data.S64

namespace SquareCover.Layer.Side.Data

/-- `(p, r, dn, dd)`: `tan(θ/2) = p/r`, half-width `dn/(2 dd)`. -/
def angles : List (Nat × Nat × Nat × Nat) :=
  S0.L ++ S1.L ++ S2.L ++ S3.L ++ S4.L ++ S5.L ++ S6.L ++ S7.L ++ S8.L ++ S9.L ++ S10.L ++ S11.L ++ S12.L ++ S13.L ++ S14.L ++ S15.L ++ S16.L ++ S17.L ++ S18.L ++ S19.L ++ S20.L ++ S21.L ++ S22.L ++ S23.L ++ S24.L ++ S25.L ++ S26.L ++ S27.L ++ S28.L ++ S29.L ++ S30.L ++ S31.L ++ S32.L ++ S33.L ++ S34.L ++ S35.L ++ S36.L ++ S37.L ++ S38.L ++ S39.L ++ S40.L ++ S41.L ++ S42.L ++ S43.L ++ S44.L ++ S45.L ++ S46.L ++ S47.L ++ S48.L ++ S49.L ++ S50.L ++ S51.L ++ S52.L ++ S53.L ++ S54.L ++ S55.L ++ S56.L ++ S57.L ++ S58.L ++ S59.L ++ S60.L ++ S61.L ++ S62.L ++ S63.L ++ S64.L

theorem angles_ok : ∀ x ∈ angles, check frOps (angleData x.1 x.2.1 x.2.2.1 x.2.2.2) = true :=
  (List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨(List.forall_mem_append.2 ⟨S0.ok,
  S1.ok⟩),
  S2.ok⟩),
  S3.ok⟩),
  S4.ok⟩),
  S5.ok⟩),
  S6.ok⟩),
  S7.ok⟩),
  S8.ok⟩),
  S9.ok⟩),
  S10.ok⟩),
  S11.ok⟩),
  S12.ok⟩),
  S13.ok⟩),
  S14.ok⟩),
  S15.ok⟩),
  S16.ok⟩),
  S17.ok⟩),
  S18.ok⟩),
  S19.ok⟩),
  S20.ok⟩),
  S21.ok⟩),
  S22.ok⟩),
  S23.ok⟩),
  S24.ok⟩),
  S25.ok⟩),
  S26.ok⟩),
  S27.ok⟩),
  S28.ok⟩),
  S29.ok⟩),
  S30.ok⟩),
  S31.ok⟩),
  S32.ok⟩),
  S33.ok⟩),
  S34.ok⟩),
  S35.ok⟩),
  S36.ok⟩),
  S37.ok⟩),
  S38.ok⟩),
  S39.ok⟩),
  S40.ok⟩),
  S41.ok⟩),
  S42.ok⟩),
  S43.ok⟩),
  S44.ok⟩),
  S45.ok⟩),
  S46.ok⟩),
  S47.ok⟩),
  S48.ok⟩),
  S49.ok⟩),
  S50.ok⟩),
  S51.ok⟩),
  S52.ok⟩),
  S53.ok⟩),
  S54.ok⟩),
  S55.ok⟩),
  S56.ok⟩),
  S57.ok⟩),
  S58.ok⟩),
  S59.ok⟩),
  S60.ok⟩),
  S61.ok⟩),
  S62.ok⟩),
  S63.ok⟩),
  S64.ok⟩)

end SquareCover.Layer.Side.Data
