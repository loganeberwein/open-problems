import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S32

theorem a0 : check frOps (angleData 12341 312500 20761 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 395273 10000000 31223 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 79137 2000000 5621 144000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 79211 2000000 1007 28800000) = true := by decide +kernel
theorem a4 : check frOps (angleData 396387 10000000 22633 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 396781 10000000 34103 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 397231 10000000 30697 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 99409 2500000 27623 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 199 5000 24793 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 398327 10000000 4459 144000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 199357 5000000 33433 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 79831 2000000 30071 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 6243 156250 27097 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 399909 10000000 24311 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 40023 1000000 21913 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 400611 10000000 32951 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 80209 2000000 5909 144000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 80287 2000000 5323 144000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 200893 5000000 23929 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 201051 5000000 863 28800000) = true := by decide +kernel
theorem a20 : check frOps (angleData 100619 2500000 32281 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 201451 5000000 29063 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 80657 2000000 26089 720000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 403629 10000000 23447 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 404037 10000000 7061 144000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 404503 10000000 31799 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 202461 5000000 28537 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 405299 10000000 25751 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 202819 5000000 4613 144000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 406039 10000000 34679 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 12703 312500 31129 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 406907 10000000 5611 144000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(12341, 312500, 20761, 720000000),
   (395273, 10000000, 31223, 720000000),
   (79137, 2000000, 5621, 144000000),
   (79211, 2000000, 1007, 28800000),
   (396387, 10000000, 22633, 720000000),
   (396781, 10000000, 34103, 720000000),
   (397231, 10000000, 30697, 720000000),
   (99409, 2500000, 27623, 720000000),
   (199, 5000, 24793, 720000000),
   (398327, 10000000, 4459, 144000000),
   (199357, 5000000, 33433, 720000000),
   (79831, 2000000, 30071, 720000000),
   (6243, 156250, 27097, 720000000),
   (399909, 10000000, 24311, 720000000),
   (40023, 1000000, 21913, 720000000),
   (400611, 10000000, 32951, 720000000),
   (80209, 2000000, 5909, 144000000),
   (80287, 2000000, 5323, 144000000),
   (200893, 5000000, 23929, 720000000),
   (201051, 5000000, 863, 28800000),
   (100619, 2500000, 32281, 720000000),
   (201451, 5000000, 29063, 720000000),
   (80657, 2000000, 26089, 720000000),
   (403629, 10000000, 23447, 720000000),
   (404037, 10000000, 7061, 144000000),
   (404503, 10000000, 31799, 720000000),
   (202461, 5000000, 28537, 720000000),
   (405299, 10000000, 25751, 720000000),
   (202819, 5000000, 4613, 144000000),
   (406039, 10000000, 34679, 720000000),
   (12703, 312500, 31129, 720000000),
   (406907, 10000000, 5611, 144000000)]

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

end SquareCover.Layer.Side.Data.S32
