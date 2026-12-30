import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S2

theorem a0 : check frOps (angleData 51619 2500000 23 2500000) = true := by decide +kernel
theorem a1 : check frOps (angleData 206563 10000000 41 5000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 103333 5000000 31 2500000) = true := by decide +kernel
theorem a3 : check frOps (angleData 206783 10000000 11 1000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 25861 1250000 1 100000) = true := by decide +kernel
theorem a5 : check frOps (angleData 206897 10000000 7633 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 103499 5000000 6911 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 207089 10000000 6193 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 207197 10000000 9359 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 5183 250000 8353 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 20743 1000000 7487 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 207529 10000000 6769 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 103809 5000000 6047 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 207723 10000000 9073 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 207843 10000000 8207 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 207951 10000000 1469 144000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 13003 625000 6623 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 41627 2000000 1181 144000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 104119 5000000 8927 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 52089 2500000 1613 144000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 104231 5000000 7199 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 208557 10000000 6481 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 208643 10000000 5903 720000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 41749 2000000 1757 144000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 208861 10000000 7919 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 41793 2000000 7057 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 104529 5000000 1267 144000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 209169 10000000 9649 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 13081 625000 8639 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 20941 1000000 7777 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 26189 1250000 6911 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 209603 10000000 6193 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(51619, 2500000, 23, 2500000),
   (206563, 10000000, 41, 5000000),
   (103333, 5000000, 31, 2500000),
   (206783, 10000000, 11, 1000000),
   (25861, 1250000, 1, 100000),
   (206897, 10000000, 7633, 720000000),
   (103499, 5000000, 6911, 720000000),
   (207089, 10000000, 6193, 720000000),
   (207197, 10000000, 9359, 720000000),
   (5183, 250000, 8353, 720000000),
   (20743, 1000000, 7487, 720000000),
   (207529, 10000000, 6769, 720000000),
   (103809, 5000000, 6047, 720000000),
   (207723, 10000000, 9073, 720000000),
   (207843, 10000000, 8207, 720000000),
   (207951, 10000000, 1469, 144000000),
   (13003, 625000, 6623, 720000000),
   (41627, 2000000, 1181, 144000000),
   (104119, 5000000, 8927, 720000000),
   (52089, 2500000, 1613, 144000000),
   (104231, 5000000, 7199, 720000000),
   (208557, 10000000, 6481, 720000000),
   (208643, 10000000, 5903, 720000000),
   (41749, 2000000, 1757, 144000000),
   (208861, 10000000, 7919, 720000000),
   (41793, 2000000, 7057, 720000000),
   (104529, 5000000, 1267, 144000000),
   (209169, 10000000, 9649, 720000000),
   (13081, 625000, 8639, 720000000),
   (20941, 1000000, 7777, 720000000),
   (26189, 1250000, 6911, 720000000),
   (209603, 10000000, 6193, 720000000)]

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

end SquareCover.Layer.Side.Data.S2
