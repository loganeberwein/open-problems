import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S35

theorem a0 : check frOps (angleData 17359 400000 37321 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 434467 10000000 33527 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 434909 10000000 30121 720000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 217653 5000000 27047 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 435777 10000000 40777 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 218157 5000000 36551 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 436797 10000000 33001 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 27327 625000 29639 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 437623 10000000 5333 144000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 219043 5000000 40007 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 219307 5000000 1441 28800000) = true := by decide +kernel
theorem a11 : check frOps (angleData 439089 10000000 259 5760000) = true := by decide +kernel
theorem a12 : check frOps (angleData 109879 2500000 29113 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 4399 100000 26183 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 88071 2000000 39337 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 220437 5000000 35399 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 441341 10000000 31849 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 441761 10000000 28631 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 442139 10000000 25801 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 442587 10000000 38711 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 443097 10000000 34729 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 88711 2000000 31223 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 443967 10000000 5621 144000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 55557 1250000 42311 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 222507 5000000 38041 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 111379 2500000 34247 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 27873 625000 30841 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 223187 5000000 27623 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 446633 10000000 997 20000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 447107 10000000 899 20000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 223767 5000000 809 20000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 223959 5000000 727 20000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(17359, 400000, 37321, 720000000),
   (434467, 10000000, 33527, 720000000),
   (434909, 10000000, 30121, 720000000),
   (217653, 5000000, 27047, 720000000),
   (435777, 10000000, 40777, 720000000),
   (218157, 5000000, 36551, 720000000),
   (436797, 10000000, 33001, 720000000),
   (27327, 625000, 29639, 720000000),
   (437623, 10000000, 5333, 144000000),
   (219043, 5000000, 40007, 720000000),
   (219307, 5000000, 1441, 28800000),
   (439089, 10000000, 259, 5760000),
   (109879, 2500000, 29113, 720000000),
   (4399, 100000, 26183, 720000000),
   (88071, 2000000, 39337, 720000000),
   (220437, 5000000, 35399, 720000000),
   (441341, 10000000, 31849, 720000000),
   (441761, 10000000, 28631, 720000000),
   (442139, 10000000, 25801, 720000000),
   (442587, 10000000, 38711, 720000000),
   (443097, 10000000, 34729, 720000000),
   (88711, 2000000, 31223, 720000000),
   (443967, 10000000, 5621, 144000000),
   (55557, 1250000, 42311, 720000000),
   (222507, 5000000, 38041, 720000000),
   (111379, 2500000, 34247, 720000000),
   (27873, 625000, 30841, 720000000),
   (223187, 5000000, 27623, 720000000),
   (446633, 10000000, 997, 20000000),
   (447107, 10000000, 899, 20000000),
   (223767, 5000000, 809, 20000000),
   (223959, 5000000, 727, 20000000)]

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

end SquareCover.Layer.Side.Data.S35
