import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S64

theorem a0 : check frOps (angleData 2047927 5000000 467183 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 2051009 5000000 420433 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 821513 2000000 75667 144000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 4112557 10000000 340513 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 82341 200000 306479 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 2060547 5000000 275857 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 4124733 10000000 248159 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 4128007 10000000 223297 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 2065477 5000000 201071 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 258319 625000 108529 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 516817 1250000 97679 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 165433 400000 87937 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 827397 2000000 79103 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 2069179 5000000 118609 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 2069813 5000000 63983 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 414047 1000000 57553 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 414123 1000000 51887 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 41421 100000 73393 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(2047927, 5000000, 467183, 720000000),
   (2051009, 5000000, 420433, 720000000),
   (821513, 2000000, 75667, 144000000),
   (4112557, 10000000, 340513, 720000000),
   (82341, 200000, 306479, 720000000),
   (2060547, 5000000, 275857, 720000000),
   (4124733, 10000000, 248159, 720000000),
   (4128007, 10000000, 223297, 720000000),
   (2065477, 5000000, 201071, 720000000),
   (258319, 625000, 108529, 720000000),
   (516817, 1250000, 97679, 720000000),
   (165433, 400000, 87937, 720000000),
   (827397, 2000000, 79103, 720000000),
   (2069179, 5000000, 118609, 720000000),
   (2069813, 5000000, 63983, 720000000),
   (414047, 1000000, 57553, 720000000),
   (414123, 1000000, 51887, 720000000),
   (41421, 100000, 73393, 720000000)]

theorem ok : ∀ x ∈ L, check frOps (angleData x.1 x.2.1 x.2.2.1 x.2.2.2) = true :=
  List.forall_mem_cons.2 ⟨a0,
  List.forall_mem_cons.2 ⟨a1,
  List.forall_mem_cons.2 ⟨a2,
  List.forall_mem_cons.2 ⟨a3,
  List.forall_mem_cons.2 ⟨a4,
  List.forall_mem_cons.2 ⟨a5,
  List.forall_mem_cons.2 ⟨a6,
  List.forall_mem_cons.2 ⟨a7,
  List.forall_mem_cons.2 ⟨a8,
  List.forall_mem_cons.2 ⟨a9,
  List.forall_mem_cons.2 ⟨a10,
  List.forall_mem_cons.2 ⟨a11,
  List.forall_mem_cons.2 ⟨a12,
  List.forall_mem_cons.2 ⟨a13,
  List.forall_mem_cons.2 ⟨a14,
  List.forall_mem_cons.2 ⟨a15,
  List.forall_mem_cons.2 ⟨a16,
  List.forall_mem_cons.2 ⟨a17,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end SquareCover.Layer.Side.Data.S64
