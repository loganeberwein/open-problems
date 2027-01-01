import SquareCover.Sound.AffForms
import SquareCover.Sound.LeafCore

/-! The accumulators of the second-order checker, end points and chords. -/

namespace SquareCover.Sound

open Real Aff

/-- Value of an affine form. -/
def _root_.SquareCover.Aff.Fm.ev (f : Fm) (ξ η τ : ℝ) : ℝ := f.a + f.x * ξ + f.y * η + f.t * τ

/-- `ξ, η, τ ∈ [-1, 1]`. -/
def Cube (ξ η τ : ℝ) : Prop := |ξ| ≤ 1 ∧ |η| ≤ 1 ∧ |τ| ≤ 1

theorem ev_near (f : Fm) {ξ η τ : ℝ} (h : Cube ξ η τ) : |f.ev ξ η τ - f.a| ≤ f.S := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : f.ev ξ η τ - f.a = f.x * ξ + f.y * η + f.t * τ := by unfold Fm.ev; ring
  rw [e]
  have k : ∀ (c : ℤ) (z : ℝ), |z| ≤ 1 → |(c : ℝ) * z| ≤ (c.natAbs : ℝ) := by
    intro c z hz
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  have a1 := k f.x ξ h1
  have a2 := k f.y η h2
  have a3 := k f.t τ h3
  have b1 := abs_add_le (f.x * ξ + f.y * η) (f.t * τ)
  have b2 := abs_add_le (f.x * ξ) (f.y * η)
  unfold Fm.S; push_cast; linarith

/-- Value of the accumulator at one digit. -/
noncomputable def _root_.SquareCover.Aff.Acc.val (A : Acc) (m : ℕ) (ξ η τ : ℝ) : ℝ :=
  (dig A.p0 m : ℝ) - dig A.n0 m + ((dig A.px m : ℝ) - dig A.nx m) * ξ + ((dig A.py m : ℝ) - dig A.ny m) * η
    + ((dig A.pt m : ℝ) - dig A.nt m) * τ

/-- Bounds for one pair of accumulators; digits from `5760` on are zero. -/
def BP (p n b : ℕ) : Prop := ∀ m, dig p m ≤ b ∧ dig n m ≤ b ∧ (5760 ≤ m → dig p m = 0 ∧ dig n m = 0)

structure _root_.SquareCover.Aff.Acc.Bd (A : Acc) (b c : ℕ) : Prop where
  o : BP A.p0 A.n0 b
  x : BP A.px A.nx c
  y : BP A.py A.ny c
  t : BP A.pt A.nt c

theorem BP.mono {p n b b' : ℕ} (h : BP p n b) (hb : b ≤ b') : BP p n b' := fun m =>
  ⟨(h m).1.trans hb, (h m).2.1.trans hb, (h m).2.2⟩
theorem BP.symm {p n b : ℕ} (h : BP p n b) : BP n p b := fun m => ⟨(h m).2.1, (h m).1, fun g => ((h m).2.2 g).symm⟩

/-- Digits of a table of densities. -/
def SmallW (w : ℕ) : Prop := ∀ m, dig w m ≤ 16384 ∧ (5760 ≤ m → dig w m = 0)

theorem addC_sound {w p n b : ℕ} {c : ℤ} {k : ℕ → ℕ → Bool} (h : Aff.addC w c p n k = true) (hw : SmallW w) (hc : c.natAbs ≤ 2097152)
    (hb : BP p n b) (hb' : b + 2 ^ 36 < 2 ^ 48) :
    ∃ p' n', k p' n' = true ∧ BP p' n' (b + 2 ^ 36) ∧ ∀ m, (dig p' m : ℝ) - dig n' m = dig p m - dig n m + dig w m * c := by
  have key : ∀ (q : ℕ) (c : ℕ), c ≤ 2097152 → (∀ m, dig q m ≤ b) → ∀ m, dig (q + w * c) m = dig q m + c * dig w m ∧ dig q m + c * dig w m ≤ b + 2 ^ 36 := by
    intro q c hc hq
    have bd : ∀ m, dig q m + c * dig w m ≤ b + 2 ^ 36 := by
      intro m
      have a1 := hq m
      have a2 := Nat.mul_le_mul hc (hw m).1
      norm_num at a2 ⊢; omega
    intro m
    refine ⟨?_, bd m⟩
    rw [mul_comm]; exact lemma4b q w c (fun i => (bd i).trans_lt hb') m
  unfold Aff.addC at h
  split at h
  · exact ⟨p, n, h, hb.mono (Nat.le_add_right _ _), fun m => by simp⟩
  · next c =>
    rw [aforce_eq] at h
    have hc : c + 1 ≤ 2097152 := hc
    have K := key p (c + 1) hc fun m => (hb m).1
    refine ⟨_, _, h, fun m => ⟨?_, (hb m).2.1.trans (Nat.le_add_right _ _), fun g => ⟨?_, ((hb m).2.2 g).2⟩⟩, fun m => ?_⟩
    · rw [(K m).1]; exact (K m).2
    · rw [(K m).1, ((hb m).2.2 g).1, (hw m).2 g]; simp
    · rw [(K m).1]; push_cast [Int.ofNat_eq_natCast]; ring
  · next c =>
    rw [aforce_eq] at h
    have hc : c + 1 ≤ 2097152 := hc
    have K := key n (c + 1) hc fun m => (hb m).2.1
    refine ⟨_, _, h, fun m => ⟨(hb m).1.trans (Nat.le_add_right _ _), ?_, fun g => ⟨((hb m).2.2 g).1, ?_⟩⟩, fun m => ?_⟩
    · rw [(K m).1]; exact (K m).2
    · rw [(K m).1, ((hb m).2.2 g).2, (hw m).2 g]; simp
    · rw [(K m).1]; push_cast [Int.negSucc_eq]; ring

/-- The tables of partial sums and of densities. -/
structure Tabs (C W : ℕ) : Prop where
  c : ∀ m, dig C m ≤ 2 ^ 40 ∧ (5760 ≤ m → dig C m = 0)
  w : SmallW W

/-- `F` is the function that the tables describe at the digit `m` for line `i`; `z` counts from the lower end of the cell. -/
def Link (C W mi mj i m : ℕ) (F : ℝ → ℝ) : Prop := ∀ j : ℕ, j ≤ 9 → ∀ z : ℝ, 4194304 * (j : ℝ) ≤ z + 16777216 → z + 16777216 ≤ 4194304 * (j + 1 : ℝ) →
  (dig C (m + (i * mi + j * mj)) : ℝ) + dig W (m + (i * mi + j * mj)) * (z + 16777216 - 4194304 * j) = F z

theorem endp_sound {C W mi mj i : ℕ} {up cst : Bool} {f : Fm} {z : ℤ} {A : Acc} {k : Acc → Bool} {b c : ℕ}
    (h : Aff.endp C W mi mj i up cst f z A k = true) (hT : Tabs C W) (hA : A.Bd b c) (hb : b + 2 ^ 41 < 2 ^ 48) (hc : c + 2 ^ 36 < 2 ^ 48) :
    ∃ A', k A' = true ∧ A'.Bd (b + 2 ^ 41) (c + 2 ^ 36) ∧ (∀ m, dig A'.p0 m ≤ dig A.p0 m + cond up (2 ^ 41) 0 ∧ dig A'.n0 m ≤ dig A.n0 m + cond up 0 (2 ^ 41)) ∧ ∀ m F, Link C W mi mj i m F → ∀ ξ η τ, Cube ξ η τ →
      A'.val m ξ η τ = A.val m ξ η τ + cond up 1 (-1) * F (cond cst (z : ℝ) (f.ev ξ η τ)) := by
  unfold Aff.endp at h
  rw [aforce_eq, aforceI_eq] at h
  obtain ⟨S, hS⟩ : ∃ S, S = cond cst 0 f.S := ⟨_, rfl⟩
  rw [← hS] at h
  obtain ⟨lo, hlo⟩ : ∃ lo : ℤ, lo = Int.sub (Int.add (cond cst z f.a) 16777216) (.ofNat S) := ⟨_, rfl⟩
  rw [← hlo] at h
  cases lo with
  | negSucc n => simp at h
  | ofNat lo =>
    simp only [aforce_eq] at h
    obtain ⟨j, hj⟩ : ∃ j, j = lo / 4194304 := ⟨_, rfl⟩
    rw [← hj] at h
    cases ht : Nat.ble (lo + 2 * S) (4194304 * (j + 1)) && Nat.ble j 9
    · rw [ht] at h; simp at h
    rw [ht] at h
    simp only at h
    rw [Bool.and_eq_true] at ht
    have t1 := Nat.le_of_ble_eq_true ht.1
    have t2 := Nat.le_of_ble_eq_true ht.2
    have t0 : 4194304 * j ≤ lo := by rw [hj]; exact Nat.mul_div_le _ _
    -- the shifted tables
    have sh : ∀ X m, dig (X >>> (48 * (i * mi + j * mj))) m = dig X (m + (i * mi + j * mj)) := fun X m => lemma4a X _ m
    have hw : SmallW (W >>> (48 * (i * mi + j * mj))) := fun m => by
      rw [sh]; exact ⟨(hT.w _).1, fun g => (hT.w _).2 (g.trans (Nat.le_add_right _ _))⟩
    set w := W >>> (48 * (i * mi + j * mj)) with hwdef
    obtain ⟨e, he⟩ : ∃ e, e = lo + S - 4194304 * j := ⟨_, rfl⟩
    have he' : e ≤ 4194304 := by omega
    rw [← he] at h
    -- the constant part
    have bd1 : ∀ m, dig (C >>> (48 * (i * mi + j * mj))) m + e * dig w m ≤ 2 ^ 41 := by
      intro m
      have a1 := (hT.c (m + (i * mi + j * mj))).1
      have a2 := Nat.mul_le_mul he' (hw m).1
      rw [sh]; norm_num at a1 a2 ⊢; omega
    have d1 : ∀ m, dig (C >>> (48 * (i * mi + j * mj)) + w * e) m = dig C (m + (i * mi + j * mj)) + e * dig w m := by
      intro m; rw [mul_comm w e, lemma4b _ _ _ (fun i => (bd1 i).trans_lt (by norm_num)), sh]
    have d2 : ∀ q, (∀ m, dig q m ≤ b) → ∀ m, dig (q + (C >>> (48 * (i * mi + j * mj)) + w * e)) m = dig q m + (dig C (m + (i * mi + j * mj)) + e * dig w m) ∧
        dig q m + (dig C (m + (i * mi + j * mj)) + e * dig w m) ≤ b + 2 ^ 41 := by
      intro q hq
      have B : ∀ m, dig q m + (dig C (m + (i * mi + j * mj)) + e * dig w m) ≤ b + 2 ^ 41 := fun m => by
        have := hq m; have := bd1 m; rw [sh] at this; omega
      exact fun m => ⟨by rw [dig_add (fun m => by rw [d1]; exact (B m).trans_lt hb), d1], B m⟩
    have bd1' : ∀ m, dig C (m + (i * mi + j * mj)) + e * dig w m ≤ 2 ^ 41 := fun m => by have := bd1 m; rw [sh] at this; exact this
    have z1 : ∀ m, 5760 ≤ m → dig C (m + (i * mi + j * mj)) + e * dig w m = 0 := fun m g => by
      rw [(hT.c _).2 (g.trans (Nat.le_add_right _ _)), (hw m).2 g]; simp
    have hlo' : (lo : ℤ) = (cond cst z f.a) + 16777216 - S := by
      have : Int.sub (Int.add (cond cst z f.a) 16777216) (.ofNat S) = (cond cst z f.a) + 16777216 - (S : ℤ) := rfl
      rw [← this]; exact hlo
    have er : (e : ℝ) = lo + S - 4194304 * j := by rw [he, Nat.cast_sub (by omega)]; push_cast; ring
    have t1r : (lo : ℝ) + 2 * S ≤ 4194304 * (j + 1) := by exact_mod_cast t1
    have t0r : 4194304 * (j : ℝ) ≤ lo := by exact_mod_cast t0
    have hlr : (lo : ℝ) = ((cond cst z f.a : ℤ) : ℝ) + 16777216 - S := by exact_mod_cast hlo'
    cases cst
    · -- affine
      simp only [Bool.cond_false] at hS hlr h ⊢
      have cx : f.x.natAbs ≤ 2097152 := by unfold Fm.S at hS; omega
      have cy : f.y.natAbs ≤ 2097152 := by unfold Fm.S at hS; omega
      have ct : f.t.natAbs ≤ 2097152 := by unfold Fm.S at hS; omega
      have val : ∀ m F, Link C W mi mj i m F → ∀ ξ η τ, Cube ξ η τ →
          (dig C (m + (i * mi + j * mj)) + e * dig w m : ℝ) + dig w m * f.x * ξ + dig w m * f.y * η + dig w m * f.t * τ = F (f.ev ξ η τ) := by
        intro m F hF ξ η τ hq
        have n := abs_le.1 (ev_near f hq)
        rw [← hS] at n
        rw [← hF j t2 (f.ev ξ η τ) (by linarith) (by linarith), hwdef, sh, er]
        unfold Fm.ev; linear_combination (dig W (m + (i * mi + j * mj)) : ℝ) * hlr
      cases up
      · simp only [Bool.cond_false] at h ⊢
        obtain ⟨nx, px, h, bx, vx⟩ := addC_sound h hw cx hA.x.symm hc
        obtain ⟨ny, py, h, By, vy⟩ := addC_sound h hw cy hA.y.symm hc
        obtain ⟨nt, pt, h, bt, vt⟩ := addC_sound h hw ct hA.t.symm hc
        have D := d2 A.n0 fun m => (hA.o m).2.1
        refine ⟨_, h, ⟨fun m => ⟨(hA.o m).1.trans (Nat.le_add_right _ _), ?_, fun g => ⟨((hA.o m).2.2 g).1, ?_⟩⟩, bx.symm, By.symm, bt.symm⟩, ?_, ?_⟩
        · show dig (A.n0 + _) m ≤ _
          rw [(D m).1]; exact (D m).2
        · show dig (A.n0 + _) m = 0
          rw [(D m).1, ((hA.o m).2.2 g).2, z1 m g]
        · intro m; refine ⟨le_rfl, ?_⟩; show dig (A.n0 + _) m ≤ _; rw [(D m).1]; exact Nat.add_le_add_left (bd1' m) _
        · intro m F hF ξ η τ hq
          rw [← val m F hF ξ η τ hq]
          unfold Acc.val
          simp only
          rw [(D m).1]; push_cast
          linear_combination (-ξ) * vx m - η * vy m - τ * vt m
      · simp only [Bool.cond_true] at h ⊢
        obtain ⟨px, nx, h, bx, vx⟩ := addC_sound h hw cx hA.x hc
        obtain ⟨py, ny, h, By, vy⟩ := addC_sound h hw cy hA.y hc
        obtain ⟨pt, nt, h, bt, vt⟩ := addC_sound h hw ct hA.t hc
        have D := d2 A.p0 fun m => (hA.o m).1
        refine ⟨_, h, ⟨fun m => ⟨?_, (hA.o m).2.1.trans (Nat.le_add_right _ _), fun g => ⟨?_, ((hA.o m).2.2 g).2⟩⟩, bx, By, bt⟩, ?_, ?_⟩
        · show dig (A.p0 + _) m ≤ _
          rw [(D m).1]; exact (D m).2
        · show dig (A.p0 + _) m = 0
          rw [(D m).1, ((hA.o m).2.2 g).1, z1 m g]
        · intro m; refine ⟨?_, le_rfl⟩; show dig (A.p0 + _) m ≤ _; rw [(D m).1]; exact Nat.add_le_add_left (bd1' m) _
        · intro m F hF ξ η τ hq
          rw [← val m F hF ξ η τ hq]
          unfold Acc.val
          simp only
          rw [(D m).1]; push_cast
          linear_combination ξ * vx m + η * vy m + τ * vt m
    · -- constant
      simp only [Bool.cond_true] at hS hlr h ⊢
      have val : ∀ m F, Link C W mi mj i m F → (dig C (m + (i * mi + j * mj)) + e * dig w m : ℝ) = F z := by
        intro m F hF
        subst hS
        push_cast at t1r er hlr
        rw [← hF j t2 z (by linarith) (by linarith), hwdef, sh, er]
        linear_combination (dig W (m + (i * mi + j * mj)) : ℝ) * hlr
      have up' : ∀ {a b c d}, BP a b c → c ≤ d → BP a b d := fun h g => h.mono g
      cases up
      · simp only [Bool.cond_false] at h ⊢
        have D := d2 A.n0 fun m => (hA.o m).2.1
        refine ⟨_, h, ⟨fun m => ⟨(hA.o m).1.trans (Nat.le_add_right _ _), ?_, fun g => ⟨((hA.o m).2.2 g).1, ?_⟩⟩,
          hA.x.mono (Nat.le_add_right _ _), hA.y.mono (Nat.le_add_right _ _), hA.t.mono (Nat.le_add_right _ _)⟩, ?_, ?_⟩
        · show dig (A.n0 + _) m ≤ _
          rw [(D m).1]; exact (D m).2
        · show dig (A.n0 + _) m = 0
          rw [(D m).1, ((hA.o m).2.2 g).2, z1 m g]
        · intro m; refine ⟨le_rfl, ?_⟩; show dig (A.n0 + _) m ≤ _; rw [(D m).1]; exact Nat.add_le_add_left (bd1' m) _
        · intro m F hF ξ η τ hq
          rw [← val m F hF]
          unfold Acc.val
          simp only
          rw [(D m).1]; push_cast; ring
      · simp only [Bool.cond_true] at h ⊢
        have D := d2 A.p0 fun m => (hA.o m).1
        refine ⟨_, h, ⟨fun m => ⟨?_, (hA.o m).2.1.trans (Nat.le_add_right _ _), fun g => ⟨?_, ((hA.o m).2.2 g).2⟩⟩,
          hA.x.mono (Nat.le_add_right _ _), hA.y.mono (Nat.le_add_right _ _), hA.t.mono (Nat.le_add_right _ _)⟩, ?_, ?_⟩
        · show dig (A.p0 + _) m ≤ _
          rw [(D m).1]; exact (D m).2
        · show dig (A.p0 + _) m = 0
          rw [(D m).1, ((hA.o m).2.2 g).1, z1 m g]
        · intro m; refine ⟨?_, le_rfl⟩; show dig (A.p0 + _) m ≤ _; rw [(D m).1]; exact Nat.add_le_add_left (bd1' m) _
        · intro m F hF ξ η τ hq
          rw [← val m F hF]
          unfold Acc.val
          simp only
          rw [(D m).1]; push_cast; ring

theorem nn_iff (z : ℤ) : Aff.nn z = true ↔ 0 ≤ z := by
  cases z with
  | ofNat n => simp [Aff.nn]
  | negSucc n => simp [Aff.nn]
theorem imin_eq (a b : ℤ) : Aff.imin a b = min a b := by
  unfold Aff.imin
  have e : Int.sub b a = b - a := rfl
  rw [e]
  split
  · next n h => rw [min_eq_left]; rw [Int.ofNat_eq_natCast] at h; omega
  · next n h => rw [min_eq_right]; rw [Int.negSucc_eq] at h; omega
theorem imax_eq (a b : ℤ) : Aff.imax a b = max a b := by
  unfold Aff.imax
  have e : Int.sub b a = b - a := rfl
  rw [e]
  split
  · next n h => rw [max_eq_right]; rw [Int.ofNat_eq_natCast] at h; omega
  · next n h => rw [max_eq_left]; rw [Int.negSucc_eq] at h; omega

/-- Two end points in a row. -/
theorem endp_two {C W mi mj i : ℕ} {A : Acc} {k : Acc → Bool} {b c : ℕ} (hT : Tabs C W) (hA : A.Bd b c) (hb : b + 2 ^ 42 < 2 ^ 48)
    (hc : c + 2 ^ 37 < 2 ^ 48) {cu cl : Bool} {fu fl : Fm} {u d : ℤ}
    (h : Aff.endp C W mi mj i true cu fu u A (fun A => Aff.endp C W mi mj i false cl fl d A k) = true) :
    ∃ A', k A' = true ∧ A'.Bd (b + 2 ^ 41) (c + 2 ^ 37) ∧ ∀ m F, Link C W mi mj i m F → ∀ ξ η τ, Cube ξ η τ →
      A'.val m ξ η τ = A.val m ξ η τ + (F (cond cu (u : ℝ) (fu.ev ξ η τ)) - F (cond cl (d : ℝ) (fl.ev ξ η τ))) := by
  have p1 : ∀ x : ℕ, x + 2 ^ 41 + 2 ^ 41 = x + 2 ^ 42 := fun x => by rw [add_assoc]; norm_num
  have p2 : ∀ x : ℕ, x + 2 ^ 36 + 2 ^ 36 = x + 2 ^ 37 := fun x => by rw [add_assoc]; norm_num
  have q1 : b + 2 ^ 41 ≤ b + 2 ^ 42 := Nat.add_le_add_left (by norm_num) _
  have q2 : c + 2 ^ 36 ≤ c + 2 ^ 37 := Nat.add_le_add_left (by norm_num) _
  obtain ⟨A1, h, B1, D1, V1⟩ := endp_sound h hT hA (q1.trans_lt hb) (q2.trans_lt hc)
  obtain ⟨A2, h, B2, D2, V2⟩ := endp_sound h hT B1 (by rw [p1]; exact hb) (by rw [p2]; exact hc)
  rw [p1, p2] at B2
  refine ⟨A2, h, ⟨fun m => ⟨?_, ?_, (B2.o m).2.2⟩, B2.x, B2.y, B2.t⟩, fun m F hF ξ η τ hq => ?_⟩
  · exact (D2 m).1.trans ((D1 m).1.trans (Nat.add_le_add_right (hA.o m).1 _))
  · exact (D2 m).2.trans (Nat.add_le_add_right ((D1 m).2.trans (hA.o m).2.1) _)
  rw [V2 m F hF ξ η τ hq, V1 m F hF ξ η τ hq]; simp only [Bool.cond_true, Bool.cond_false]; ring

theorem isub_eq (a b : ℤ) : Int.sub a b = a - b := rfl
theorem iadd_eq (a b : ℤ) : Int.add a b = a + b := rfl

/-- **One line.** The accumulator grows by the mass of an interval that contains the chord. -/
theorem chord_sound {C W mi mj i : ℕ} {h1 h2 l1 l2 : Fm} {A : Acc} {k : Acc → Bool} {b c : ℕ}
    (h : Aff.chord C W mi mj i h1 h2 l1 l2 A k = true) (hT : Tabs C W) (hA : A.Bd b c) (hb : b + 2 ^ 42 < 2 ^ 48) (hc : c + 2 ^ 37 < 2 ^ 48) :
    ∃ A', k A' = true ∧ A'.Bd (b + 2 ^ 41) (c + 2 ^ 37) ∧ ∀ m F, Link C W mi mj i m F → ∀ ξ η τ, Cube ξ η τ →
      ∃ l u : ℝ, l ≤ u ∧ (∀ y, l1.ev ξ η τ ≤ y → l2.ev ξ η τ ≤ y → y ≤ h1.ev ξ η τ → y ≤ h2.ev ξ η τ → l ≤ y ∧ y ≤ u) ∧
        A'.val m ξ η τ = A.val m ξ η τ + (F u - F l) := by
  unfold Aff.chord at h
  simp only [aforce_eq] at h
  generalize Aff.nn (Int.sub (Int.sub h1.a h2.a) 1) = bh at h
  generalize Aff.nn (Int.sub (Int.sub l2.a l1.a) 1) = bl at h
  obtain ⟨H, hH⟩ : ∃ H, H = cond bh h2 h1 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = cond bl l2 l1 := ⟨_, rfl⟩
  have eH : cond bh h2.S h1.S = H.S := by rw [hH]; cases bh <;> rfl
  have eL : cond bl l2.S l1.S = L.S := by rw [hL]; cases bl <;> rfl
  rw [eH, eL, ← hH, ← hL] at h
  split at h
  · next ht =>
    rw [nn_iff] at ht
    have ht : ((H.x - L.x).natAbs + (H.y - L.y).natAbs + (H.t - L.t).natAbs : ℤ) ≤ H.a - L.a := by
      simp only [isub_eq, Int.ofNat_eq_natCast] at ht
      push_cast at ht ⊢; linarith
    simp only [aforceI_eq] at h
    obtain ⟨A', h, B, V⟩ := endp_two hT hA hb hc h
    refine ⟨A', h, B, fun m F hF ξ η τ hq => ?_⟩
    have nu := abs_le.1 (ev_near H hq)
    have nl := abs_le.1 (ev_near L hq)
    have gap : L.ev ξ η τ ≤ H.ev ξ η τ := by
      have n := abs_le.1 (ev_near ⟨H.a - L.a, H.x - L.x, H.y - L.y, H.t - L.t⟩ hq)
      have e : Fm.ev ⟨H.a - L.a, H.x - L.x, H.y - L.y, H.t - L.t⟩ ξ η τ = H.ev ξ η τ - L.ev ξ η τ := by unfold Fm.ev; push_cast; ring
      have hr : ((Fm.S ⟨H.a - L.a, H.x - L.x, H.y - L.y, H.t - L.t⟩ : ℕ) : ℝ) ≤ ((H.a - L.a : ℤ) : ℝ) := by
        have : ((Fm.S ⟨H.a - L.a, H.x - L.x, H.y - L.y, H.t - L.t⟩ : ℕ) : ℤ) ≤ H.a - L.a := by unfold Fm.S; push_cast; push_cast at ht; exact ht
        exact_mod_cast this
      rw [e] at n; simp only at n; linarith [n.1]
    have gu : ∀ cu : Bool, H.ev ξ η τ ≤ cond cu ((Int.add H.a (.ofNat H.S) : ℤ) : ℝ) (H.ev ξ η τ) := by
      intro cu; cases cu
      · exact le_rfl
      · have : ((Int.add H.a (.ofNat H.S) : ℤ) : ℝ) = H.a + H.S := by rw [iadd_eq, Int.ofNat_eq_natCast]; push_cast; ring
        simp only [Bool.cond_true]; rw [this]; linarith
    have gl : ∀ cl : Bool, cond cl ((Int.sub L.a (.ofNat L.S) : ℤ) : ℝ) (L.ev ξ η τ) ≤ L.ev ξ η τ := by
      intro cl; cases cl
      · exact le_rfl
      · have : ((Int.sub L.a (.ofNat L.S) : ℤ) : ℝ) = L.a - L.S := by rw [isub_eq, Int.ofNat_eq_natCast]; push_cast; ring
        simp only [Bool.cond_true]; rw [this]; linarith
    refine ⟨_, _, ((gl _).trans gap).trans (gu _), fun y y1 y2 y3 y4 => ⟨(gl _).trans ?_, le_trans ?_ (gu _)⟩, V m F hF ξ η τ hq⟩
    · rw [hL]; cases bl <;> assumption
    · rw [hH]; cases bh <;> assumption
  · simp only [aforceI_eq, imin_eq, imax_eq] at h
    obtain ⟨u, hu⟩ : ∃ u : ℤ, u = min (Int.add h1.a (.ofNat h1.S)) (Int.add h2.a (.ofNat h2.S)) := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d : ℤ, d = max (Int.sub l1.a (.ofNat l1.S)) (Int.sub l2.a (.ofNat l2.S)) := ⟨_, rfl⟩
    rw [← hu, ← hd] at h
    have inside : ∀ ξ η τ, Cube ξ η τ → ∀ y, l1.ev ξ η τ ≤ y → l2.ev ξ η τ ≤ y → y ≤ h1.ev ξ η τ → y ≤ h2.ev ξ η τ → (d : ℝ) ≤ y ∧ y ≤ u := by
      intro ξ η τ hq y y1 y2 y3 y4
      have a1 := abs_le.1 (ev_near h1 hq)
      have a2 := abs_le.1 (ev_near h2 hq)
      have a3 := abs_le.1 (ev_near l1 hq)
      have a4 := abs_le.1 (ev_near l2 hq)
      have ad : ∀ f : Fm, ((Int.add f.a (.ofNat f.S) : ℤ) : ℝ) = f.a + f.S := fun f => by rw [iadd_eq, Int.ofNat_eq_natCast]; push_cast; ring
      have sb : ∀ f : Fm, ((Int.sub f.a (.ofNat f.S) : ℤ) : ℝ) = f.a - f.S := fun f => by rw [isub_eq, Int.ofNat_eq_natCast]; push_cast; ring
      constructor
      · rw [hd, Int.cast_max, sb, sb]; exact max_le (by linarith) (by linarith)
      · rw [hu, Int.cast_min, ad, ad]; exact le_min (by linarith) (by linarith)
    split at h
    · next ht =>
      rw [nn_iff] at ht
      have ht : u ≤ d := by have : Int.sub d u = d - u := rfl; rw [this] at ht; linarith
      have htr : (u : ℝ) ≤ d := by exact_mod_cast ht
      refine ⟨A, h, ⟨hA.o.mono (Nat.le_add_right _ _), hA.x.mono (Nat.le_add_right _ _), hA.y.mono (Nat.le_add_right _ _), hA.t.mono (Nat.le_add_right _ _)⟩,
        fun m F _ ξ η τ hq => ⟨u, u, le_rfl, fun y y1 y2 y3 y4 => ?_, by ring⟩⟩
      obtain ⟨p, q⟩ := inside ξ η τ hq y y1 y2 y3 y4
      exact ⟨htr.trans p, q⟩
    · next ht =>
      have ht : d ≤ u := by
        have : Int.sub d u = d - u := rfl
        have g : ¬ 0 ≤ Int.sub d u := fun g => by rw [(nn_iff _).2 g] at ht; exact Bool.noConfusion ht
        rw [this] at g; omega
      obtain ⟨A', h, B, V⟩ := endp_two hT hA hb hc h
      exact ⟨A', h, B, fun m F hF ξ η τ hq => ⟨d, u, by exact_mod_cast ht, inside ξ η τ hq, V m F hF ξ η τ hq⟩⟩

end SquareCover.Sound
