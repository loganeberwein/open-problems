/-
  The exact fractions of `Check.lean` are sound, and a list of checked angles that covers
  `1/50 < tan(θ/2) ≤ √2 - 1` gives the mass bound for every such tilt.
-/
import SquareCover.Layer.Side.Sim
import SquareCover.Layer.Side.Geometry

namespace SquareCover.Layer.Side

open MeasureTheory

/-! ### Fractions -/

def FrR (a : Fr) (x : ℝ) : Prop := a.d ≠ 0 ∧ (a.n : ℝ) / a.d = x

theorem FrR_mk (n : Int) (d : Nat) (hd : d ≠ 0) : FrR (Fr.mk' n d) ((n : ℝ) / d) := by
  set g := Nat.gcd n.natAbs d with hg
  have g0 : g ≠ 0 := fun e => hd (Nat.gcd_eq_zero_iff.1 (hg ▸ e)).2
  have gn : (g : Int) ∣ n := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
  have gd : g ∣ d := Nat.gcd_dvd_right _ _
  have en : (n.tdiv g : ℝ) * g = n := by exact_mod_cast Int.tdiv_mul_cancel gn
  have ed : ((d / g : ℕ) : ℝ) * g = d := by exact_mod_cast Nat.div_mul_cancel gd
  have d0 : d / g ≠ 0 := by
    intro e
    apply hd
    rw [← Nat.div_mul_cancel gd, e, Nat.zero_mul]
  refine ⟨d0, ?_⟩
  show ((n.tdiv g : Int) : ℝ) / ((d / g : ℕ) : ℝ) = (n : ℝ) / d
  have g0' : (g : ℝ) ≠ 0 := by exact_mod_cast g0
  rw [← en, ← ed, mul_div_mul_right _ _ g0']

theorem frSound : Sound frOps FrR where
  fn hx hy := hx.2.symm.trans hy.2
  ofFrac n d hd := FrR_mk n d hd
  add := by
    rintro ⟨an, ad⟩ ⟨bn, bd⟩ x y ⟨a0, rfl⟩ ⟨b0, rfl⟩
    have := FrR_mk (an * bd + bn * ad) (ad * bd) (mul_ne_zero a0 b0)
    have a0' : (ad : ℝ) ≠ 0 := by exact_mod_cast a0
    have b0' : (bd : ℝ) ≠ 0 := by exact_mod_cast b0
    rw [div_add_div _ _ a0' b0']
    push_cast at this ⊢
    rwa [mul_comm (ad : ℝ) (bn : ℝ)]
  sub := by
    rintro ⟨an, ad⟩ ⟨bn, bd⟩ x y ⟨a0, rfl⟩ ⟨b0, rfl⟩
    have := FrR_mk (an * bd - bn * ad) (ad * bd) (mul_ne_zero a0 b0)
    have a0' : (ad : ℝ) ≠ 0 := by exact_mod_cast a0
    have b0' : (bd : ℝ) ≠ 0 := by exact_mod_cast b0
    rw [div_sub_div _ _ a0' b0']
    push_cast at this ⊢
    rwa [mul_comm (ad : ℝ) (bn : ℝ)]
  mul := by
    rintro ⟨an, ad⟩ ⟨bn, bd⟩ x y ⟨a0, rfl⟩ ⟨b0, rfl⟩
    have := FrR_mk (an * bn) (ad * bd) (mul_ne_zero a0 b0)
    rw [div_mul_div_comm]
    push_cast at this ⊢
    exact this
  div := by
    rintro ⟨an, ad⟩ ⟨bn, bd⟩ x y ⟨a0, rfl⟩ ⟨b0, rfl⟩ y0
    have bn0 : bn ≠ 0 := by
      rintro rfl
      exact y0 (by simp)
    have := FrR_mk (an * bd * bn.sign) (ad * bn.natAbs)
      (mul_ne_zero a0 (Int.natAbs_ne_zero.2 bn0))
    have a0' : (ad : ℝ) ≠ 0 := by exact_mod_cast a0
    have b0' : (bd : ℝ) ≠ 0 := by exact_mod_cast b0
    have bn' : (bn : ℝ) ≠ 0 := by exact_mod_cast bn0
    have e : (an : ℝ) / ad / ((bn : ℝ) / bd)
        = ((an * bd * bn.sign : Int) : ℝ) / ((ad * bn.natAbs : ℕ) : ℝ) := by
      have ab : ((bn.natAbs : ℕ) : ℝ) = |(bn : ℝ)| := by
        rw [← Int.cast_abs]; exact Nat.cast_natAbs bn
      push_cast [ab]
      rcases lt_or_gt_of_ne bn0 with c | c
      · have c' : (bn : ℝ) < 0 := by exact_mod_cast c
        rw [Int.sign_eq_neg_one_of_neg c, abs_of_neg c']
        push_cast; field_simp
      · have c' : (0 : ℝ) < bn := by exact_mod_cast c
        rw [Int.sign_eq_one_of_pos c, abs_of_pos c']
        push_cast; field_simp
    rw [e]; exact this
  le0 := by
    rintro ⟨n, d⟩ x v ⟨d0, rfl⟩ h
    have h' : (if d = 0 then none else some (decide (n ≤ 0))) = some v := h
    rw [if_neg d0, Option.some.injEq] at h'
    have dp : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero d0
    rw [← h', decide_eq_true_iff, div_le_iff₀ dp, zero_mul]
    exact_mod_cast Iff.rfl

/-! ### Conditions on a row `(p, r, dn, dd)` -/

abbrev Row := Nat × Nat × Nat × Nat

def rowOK : Row → Bool
  | (p, r, dn, dd) =>
    let M := r * r + p * p
    let C := r * r - p * p
    let S := 2 * r * p
    decide (0 < p) && decide (0 < r) && decide (0 < dd) && decide (dn * r ≤ 2 * p * dd) &&
    decide (p ≤ r) && decide (S ≤ C) &&
    decide (2 * ((dd + dn) * (dd + dn) - dd * dd) * (C + S) < dd * (dd + dn) * M) &&
    decide (C * (dd + dn) ≤ M * dd) &&
    decide ((dd + dn) * (C + S) < 2 * dd * M)

/-- The rows cover `(n/d, 207107/500000]` when this is `true`. -/
def cov : List Row → Nat → Nat → Bool
  | [], n, d => decide (207107 * d ≤ 500000 * n)
  | (p, r, dn, dd) :: l, n, d =>
    decide ((2 * p * dd - dn * r) * d ≤ n * (2 * r * dd)) &&
      (if n * (2 * r * dd) ≤ (2 * p * dd + dn * r) * d
        then cov l (2 * p * dd + dn * r) (2 * r * dd) else cov l n d)

theorem cov_spec (l : List Row) (hl : ∀ x ∈ l, rowOK x = true) (n d : Nat) (d0 : 0 < d)
    (h : cov l n d = true) (τ : ℝ) (h1 : (n : ℝ) / d < τ) (h2 : τ ≤ 207107 / 500000) :
    ∃ p r dn dd, (p, r, dn, dd) ∈ l ∧ |τ - p / r| ≤ (dn : ℝ) / dd / 2 := by
  induction l generalizing n d with
  | nil =>
    have h' : 207107 * d ≤ 500000 * n := of_decide_eq_true h
    have d0' : (0 : ℝ) < d := by exact_mod_cast d0
    have c : (207107 : ℝ) * d ≤ 500000 * n := by exact_mod_cast h'
    have : (207107 : ℝ) / 500000 ≤ n / d := by
      rw [div_le_div_iff₀ (by norm_num) d0']; linarith
    linarith
  | cons x l ih =>
    obtain ⟨p, r, dn, dd⟩ := x
    have ok := hl _ List.mem_cons_self
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, r0⟩, dd0⟩, low⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ok
    rw [cov, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlo, hrest⟩ := h
    have r0' : (0 : ℝ) < r := by exact_mod_cast r0
    have dd0' : (0 : ℝ) < dd := by exact_mod_cast dd0
    have d0' : (0 : ℝ) < d := by exact_mod_cast d0
    have hd0 : 0 < 2 * r * dd := Nat.mul_pos (Nat.mul_pos two_pos r0) dd0
    have lo_le : ((2 * p * dd - dn * r : ℕ) : ℝ) / (2 * r * dd : ℕ) ≤ n / d := by
      rw [div_le_div_iff₀ (by exact_mod_cast hd0) d0']; exact_mod_cast hlo
    have elo : ((2 * p * dd - dn * r : ℕ) : ℝ) / (2 * r * dd : ℕ) = p / r - (dn : ℝ) / dd / 2 := by
      rw [Nat.cast_sub low]; push_cast; field_simp
    have ehi : ((2 * p * dd + dn * r : ℕ) : ℝ) / (2 * r * dd : ℕ) = p / r + (dn : ℝ) / dd / 2 := by
      push_cast; field_simp
    by_cases hit : τ ≤ p / r + (dn : ℝ) / dd / 2
    · refine ⟨p, r, dn, dd, List.mem_cons_self, abs_le.2 ⟨?_, by linarith⟩⟩
      rw [elo] at lo_le
      linarith
    have tl : ∀ x ∈ l, rowOK x = true := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have fin : ∀ n' d' : Nat, 0 < d' → cov l n' d' = true → (n' : ℝ) / d' < τ →
        ∃ p r dn' dd', (p, r, dn', dd') ∈ (p, r, dn, dd) :: l ∧ |τ - p / r| ≤ (dn' : ℝ) / dd' / 2 := by
      intro n' d' p0 c lt
      obtain ⟨p', r', a, b, m, k⟩ := ih tl n' d' p0 c lt
      exact ⟨p', r', a, b, List.mem_cons_of_mem _ m, k⟩
    split_ifs at hrest
    · refine ?_
      obtain ⟨p', r', a, b, m, k⟩ := ih tl _ _ hd0 hrest (by rw [ehi]; exact not_le.1 hit)
      exact ⟨p', r', a, b, List.mem_cons_of_mem _ m, k⟩
    · obtain ⟨p', r', a, b, m, k⟩ := ih tl n d d0 hrest h1
      exact ⟨p', r', a, b, List.mem_cons_of_mem _ m, k⟩

/-! ### The tilts covered by the rows -/

noncomputable def rowSq (p r dn dd : Nat) : Sq where
  c := ((r : ℝ) ^ 2 - (p : ℝ) ^ 2) / ((r : ℝ) ^ 2 + (p : ℝ) ^ 2)
  s := 2 * r * p / ((r : ℝ) ^ 2 + (p : ℝ) ^ 2)
  a := ((dd : ℝ) + dn) / dd
  sig := (dd : ℝ) / ((dd : ℝ) + dn)
  ntan := 6

theorem mu_le_of_row (p r dn dd : Nat) (ok : rowOK (p, r, dn, dd) = true)
    (chk : check frOps (angleData p r dn dd) = true) (z : ℝ × ℝ) (c s τ : ℝ) (τ0 : 0 ≤ τ)
    (hc : c = (1 - τ ^ 2) / (1 + τ ^ 2)) (hs : s = 2 * τ / (1 + τ ^ 2))
    (near : |τ - p / r| ≤ (dn : ℝ) / dd / 2) : mu (openSq 1 z c s) ≤ 1 := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨p0, r0⟩, dd0⟩, _⟩, pr⟩, sc⟩, off⟩, cut⟩, wide⟩ := ok
  have p0' : (0 : ℝ) < p := by exact_mod_cast p0
  have r0' : (0 : ℝ) < r := by exact_mod_cast r0
  have dd0' : (0 : ℝ) < dd := by exact_mod_cast dd0
  have dn0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have pr' : (p : ℝ) ≤ r := by exact_mod_cast pr
  have M0 : (0 : ℝ) < (r : ℝ) ^ 2 + (p : ℝ) ^ 2 := by positivity
  have eC : ((r * r - p * p : ℕ) : ℝ) = (r : ℝ) ^ 2 - (p : ℝ) ^ 2 := by
    rw [Nat.cast_sub (Nat.mul_le_mul pr pr)]; push_cast; ring
  have eD : (((dd + dn) * (dd + dn) - dd * dd : ℕ) : ℝ) = ((dd : ℝ) + dn) ^ 2 - (dd : ℝ) ^ 2 := by
    rw [Nat.cast_sub (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _))]
    push_cast; ring
  have sc' : (2 : ℝ) * r * p ≤ (r : ℝ) ^ 2 - (p : ℝ) ^ 2 := by
    rw [← eC]; exact_mod_cast sc
  have off' : 2 * (((dd : ℝ) + dn) ^ 2 - (dd : ℝ) ^ 2) * (((r : ℝ) ^ 2 - (p : ℝ) ^ 2) + 2 * r * p)
      < (dd : ℝ) * ((dd : ℝ) + dn) * ((r : ℝ) ^ 2 + (p : ℝ) ^ 2) := by
    have := (Nat.cast_lt (α := ℝ)).2 off
    rw [Nat.cast_mul, Nat.cast_mul, eD, Nat.cast_add, eC] at this
    push_cast at this
    linear_combination this
  have cut' : ((r : ℝ) ^ 2 - (p : ℝ) ^ 2) * ((dd : ℝ) + dn)
      ≤ ((r : ℝ) ^ 2 + (p : ℝ) ^ 2) * dd := by
    have := (Nat.cast_le (α := ℝ)).2 cut
    rw [Nat.cast_mul, eC] at this
    push_cast at this
    linear_combination this
  have wide' : ((dd : ℝ) + dn) * (((r : ℝ) ^ 2 - (p : ℝ) ^ 2) + 2 * r * p)
      < 2 * dd * ((r : ℝ) ^ 2 + (p : ℝ) ^ 2) := by
    have := (Nat.cast_lt (α := ℝ)).2 wide
    rw [Nat.cast_mul, Nat.cast_add (r * r - p * p), eC] at this
    push_cast at this
    linear_combination this
  set g := rowSq p r dn dd with hg
  have dsum : (0 : ℝ) < (dd : ℝ) + dn := by linarith
  have G : g.Good := by
    have gs : g.s = 2 * r * p / ((r : ℝ) ^ 2 + (p : ℝ) ^ 2) := rfl
    have gc : g.c = ((r : ℝ) ^ 2 - (p : ℝ) ^ 2) / ((r : ℝ) ^ 2 + (p : ℝ) ^ 2) := rfl
    have ga : g.a = ((dd : ℝ) + dn) / dd := rfl
    have gsig : g.sig = (dd : ℝ) / ((dd : ℝ) + dn) := rfl
    constructor
    · rw [gs]; positivity
    · rw [gs, gc]; exact div_le_div_of_nonneg_right sc' M0.le
    · rw [gs, gc]; field_simp; ring
    · rw [gsig]; positivity
    · rw [gsig, div_le_one dsum]; linarith
    · rw [ga, one_le_div dd0']; linarith
    · exact Nat.succ_le_of_lt (by norm_num : 0 < 6)
    · have e : g.off = (((dd : ℝ) + dn) ^ 2 - (dd : ℝ) ^ 2)
          * (((r : ℝ) ^ 2 - (p : ℝ) ^ 2) + 2 * r * p)
          / (2 * ((dd : ℝ) * ((dd : ℝ) + dn) * ((r : ℝ) ^ 2 + (p : ℝ) ^ 2))) := by
        unfold Sq.off; rw [ga, gsig, gc, gs]; field_simp
      rw [e, div_lt_iff₀ (by positivity)]
      linarith
    · rw [gc, ga, sub_nonpos, div_mul_div_comm, div_le_one (by positivity)]
      linarith
    · have e : g.c * g.a ≤ 1 := by
        rw [gc, ga, div_mul_div_comm, div_le_one (by positivity)]
        linarith
      unfold Sq.tp; linarith
  have rel : AngRel FrR (angleData p r dn dd) g := by
    have M0n : r * r + p * p ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (Nat.mul_pos r0 r0) _)
    refine ⟨?_, ?_, ?_, ?_, rfl⟩
    · have := FrR_mk ((r * r : ℕ) - (p * p : ℕ)) (r * r + p * p) M0n
      have e : g.c = ((((r * r : ℕ) : Int) - ((p * p : ℕ) : Int) : Int) : ℝ)
          / ((r * r + p * p : ℕ) : ℝ) := by
        show ((r : ℝ) ^ 2 - (p : ℝ) ^ 2) / ((r : ℝ) ^ 2 + (p : ℝ) ^ 2) = _
        push_cast; ring
      rw [e]; exact this
    · have := FrR_mk ((2 * r * p : ℕ) : Int) (r * r + p * p) M0n
      have e : g.s = (((2 * r * p : ℕ) : Int) : ℝ) / ((r * r + p * p : ℕ) : ℝ) := by
        show 2 * r * p / ((r : ℝ) ^ 2 + (p : ℝ) ^ 2) = _
        push_cast; ring
      rw [e]; exact this
    · have := FrR_mk ((dd + dn : ℕ) : Int) dd (Nat.ne_of_gt dd0)
      have e : g.a = (((dd + dn : ℕ) : Int) : ℝ) / (dd : ℝ) := by
        show ((dd : ℝ) + dn) / dd = _
        push_cast; ring
      rw [e]; exact this
    · have := FrR_mk (dd : Int) (dd + dn) (by omega)
      have e : g.sig = ((dd : Int) : ℝ) / ((dd + dn : ℕ) : ℝ) := by
        show (dd : ℝ) / ((dd : ℝ) + dn) = _
        push_cast; ring
      rw [e]; exact this
  have V : Vertex g := fun t t1 t2 y => check_sim frSound rel G chk t t1 t2 y
  have sa : g.sig * g.a = 1 := by
    show (dd : ℝ) / ((dd : ℝ) + dn) * (((dd : ℝ) + dn) / dd) = 1
    field_simp
  have wd : g.a * (g.c + g.s) < 2 := by
    have e : g.a * (g.c + g.s) = ((dd : ℝ) + dn) * (((r : ℝ) ^ 2 - (p : ℝ) ^ 2) + 2 * r * p)
        / ((dd : ℝ) * ((r : ℝ) ^ 2 + (p : ℝ) ^ 2)) := by
      show ((dd : ℝ) + dn) / dd * (((r : ℝ) ^ 2 - (p : ℝ) ^ 2) / ((r : ℝ) ^ 2 + (p : ℝ) ^ 2)
        + 2 * r * p / ((r : ℝ) ^ 2 + (p : ℝ) ^ 2)) = _
      field_simp
    rw [e, div_lt_iff₀ (by positivity)]
    linarith
  set σ := (p : ℝ) / r with hσ
  have σ0 : 0 ≤ σ := by positivity
  have gc : g.c = (1 - σ ^ 2) / (1 + σ ^ 2) := by
    show ((r : ℝ) ^ 2 - (p : ℝ) ^ 2) / ((r : ℝ) ^ 2 + (p : ℝ) ^ 2) = _
    rw [hσ]; field_simp
  have gs : g.s = 2 * σ / (1 + σ ^ 2) := by
    show 2 * r * p / ((r : ℝ) ^ 2 + (p : ℝ) ^ 2) = _
    rw [hσ]; field_simp
  have t1 : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  have s1 : (0 : ℝ) < 1 + σ ^ 2 := by positivity
  have hu : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs]; field_simp; ring
  refine mu_le_of_vertex G V sa wd z c s hu ?_
  have cr1 : |c * g.c + s * g.s| ≤ 1 := by
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    have : (c * g.c + s * g.s) ^ 2 + (s * g.c - c * g.s) ^ 2 = 1 := by
      linear_combination (g.c ^ 2 + g.s ^ 2) * hu + G.unit
    nlinarith [sq_nonneg (s * g.c - c * g.s)]
  have srb : |s * g.c - c * g.s| ≤ 2 * |τ - σ| := by
    have e : s * g.c - c * g.s = 2 * (τ - σ) * (1 + τ * σ) / ((1 + τ ^ 2) * (1 + σ ^ 2)) := by
      rw [hc, hs, gc, gs]; field_simp; ring
    have ts : 0 ≤ τ * σ := mul_nonneg τ0 σ0
    rw [e, abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos t1 s1), abs_two,
      abs_of_nonneg (show 0 ≤ 1 + τ * σ by linarith), div_le_iff₀ (mul_pos t1 s1)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_nonneg (τ - σ), mul_nonneg (sq_nonneg τ) (sq_nonneg σ)]
  have : g.a = 1 + (dn : ℝ) / dd := by
    show ((dd : ℝ) + dn) / dd = _
    field_simp
  rw [this]
  linarith

theorem mu_le_of_rows (L : List Row) (hchk : ∀ x ∈ L, check frOps (angleData x.1 x.2.1 x.2.2.1 x.2.2.2) = true)
    (hrow : ∀ x ∈ L, rowOK x = true) (hcov : cov L 1 50 = true) (z : ℝ × ℝ) (c s τ : ℝ)
    (τ1 : 1 / 50 < τ) (τ2 : τ ≤ 207107 / 500000)
    (hc : c = (1 - τ ^ 2) / (1 + τ ^ 2)) (hs : s = 2 * τ / (1 + τ ^ 2)) :
    mu (openSq 1 z c s) ≤ 1 := by
  obtain ⟨p, r, dn, dd, m, near⟩ :=
    cov_spec L hrow 1 50 (by norm_num) hcov τ (by push_cast; exact τ1) τ2
  have chk := hchk _ m
  dsimp only at chk
  exact mu_le_of_row p r dn dd (hrow _ m) chk z c s τ (by linarith) hc hs near

end SquareCover.Layer.Side
