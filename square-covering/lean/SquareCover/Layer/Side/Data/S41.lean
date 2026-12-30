import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S41

theorem a0 : check frOps (angleData 268791 5000000 43727 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 269079 5000000 39217 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 13471 250000 58991 720000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 269809 5000000 53041 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 270159 5000000 47759 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 135237 2500000 42961 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 108303 2000000 38687 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 271093 5000000 57937 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 542951 10000000 52223 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 13591 250000 46993 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 27213 500000 42287 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 544817 10000000 37921 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 136369 2500000 2279 28800000) = true := by decide +kernel
theorem a13 : check frOps (angleData 136557 2500000 51313 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 109381 2000000 1847 28800000) = true := by decide +kernel
theorem a15 : check frOps (angleData 273757 5000000 41521 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 109647 2000000 62303 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 549057 10000000 11213 144000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 549797 10000000 10099 144000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 550463 10000000 45409 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 275531 5000000 40847 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 551771 10000000 61249 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 552579 10000000 55103 720000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 276653 5000000 9917 144000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 13849 250000 44591 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 554549 10000000 1609 28800000) = true := by decide +kernel
theorem a26 : check frOps (angleData 555247 10000000 60287 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 278021 5000000 54193 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 556757 10000000 48767 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 2787 50000 1753 28800000) = true := by decide +kernel
theorem a30 : check frOps (angleData 279081 5000000 65903 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 559031 10000000 59233 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(268791, 5000000, 43727, 720000000),
   (269079, 5000000, 39217, 720000000),
   (13471, 250000, 58991, 720000000),
   (269809, 5000000, 53041, 720000000),
   (270159, 5000000, 47759, 720000000),
   (135237, 2500000, 42961, 720000000),
   (108303, 2000000, 38687, 720000000),
   (271093, 5000000, 57937, 720000000),
   (542951, 10000000, 52223, 720000000),
   (13591, 250000, 46993, 720000000),
   (27213, 500000, 42287, 720000000),
   (544817, 10000000, 37921, 720000000),
   (136369, 2500000, 2279, 28800000),
   (136557, 2500000, 51313, 720000000),
   (109381, 2000000, 1847, 28800000),
   (273757, 5000000, 41521, 720000000),
   (109647, 2000000, 62303, 720000000),
   (549057, 10000000, 11213, 144000000),
   (549797, 10000000, 10099, 144000000),
   (550463, 10000000, 45409, 720000000),
   (275531, 5000000, 40847, 720000000),
   (551771, 10000000, 61249, 720000000),
   (552579, 10000000, 55103, 720000000),
   (276653, 5000000, 9917, 144000000),
   (13849, 250000, 44591, 720000000),
   (554549, 10000000, 1609, 28800000),
   (555247, 10000000, 60287, 720000000),
   (278021, 5000000, 54193, 720000000),
   (556757, 10000000, 48767, 720000000),
   (2787, 50000, 1753, 28800000),
   (279081, 5000000, 65903, 720000000),
   (559031, 10000000, 59233, 720000000)]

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
  List.forall_mem_cons.2 ⟨a18,
  List.forall_mem_cons.2 ⟨a19,
  List.forall_mem_cons.2 ⟨a20,
  List.forall_mem_cons.2 ⟨a21,
  List.forall_mem_cons.2 ⟨a22,
  List.forall_mem_cons.2 ⟨a23,
  List.forall_mem_cons.2 ⟨a24,
  List.forall_mem_cons.2 ⟨a25,
  List.forall_mem_cons.2 ⟨a26,
  List.forall_mem_cons.2 ⟨a27,
  List.forall_mem_cons.2 ⟨a28,
  List.forall_mem_cons.2 ⟨a29,
  List.forall_mem_cons.2 ⟨a30,
  List.forall_mem_cons.2 ⟨a31,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end SquareCover.Layer.Side.Data.S41
