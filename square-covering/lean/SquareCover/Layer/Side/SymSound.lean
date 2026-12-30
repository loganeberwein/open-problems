/-
  Soundness of the rational functions of `Sym.lean` at a fixed `0 < τ ≤ 1/50`, and the resulting
  mass bound for the tilts `tan(θ/2) = τ`.
-/
import SquareCover.Layer.Side.Sym
import SquareCover.Layer.Side.Sim
import SquareCover.Layer.Side.Geometry

namespace SquareCover.Layer.Side

open MeasureTheory

def ev (τ : ℝ) : Poly → ℝ
  | [] => 0
  | a :: p => a + τ * ev τ p

variable (τ : ℝ)

@[simp] theorem ev_nil : ev τ [] = 0 := rfl
@[simp] theorem ev_cons (a : Int) (p : Poly) : ev τ (a :: p) = a + τ * ev τ p := rfl

theorem ev_padd (p q : Poly) : ev τ (padd p q) = ev τ p + ev τ q := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons a p ih =>
    cases q with
    | nil => simp [padd]
    | cons b q => simp only [padd, ev_cons, ih, Int.cast_add]; ring

theorem ev_map (k : Int) (p : Poly) : ev τ (p.map (k * ·)) = k * ev τ p := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.map_cons, ev_cons, ih, Int.cast_mul]; ring

theorem ev_pneg (p : Poly) : ev τ (pneg p) = -ev τ p := by
  induction p with
  | nil => simp [pneg]
  | cons a p ih =>
    simp only [pneg, List.map_cons, ev_cons, Int.cast_neg] at ih ⊢
    rw [ih]; ring

theorem ev_pscale (k : Int) (p : Poly) : ev τ (pscale k p) = k * ev τ p := ev_map τ k p

theorem ev_pmul (p q : Poly) : ev τ (pmul p q) = ev τ p * ev τ q := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih =>
    simp only [pmul, ev_padd, ev_pscale, ev_cons, ih, Int.cast_zero]; ring

theorem ev_trim (p : Poly) : ev τ (trim p) = ev τ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [ev_cons, ← ih, trim]
    split
    next e =>
      rw [e]
      split_ifs with h
      · have : a = 0 := by simpa using h
        simp [this]
      · simp
    next => simp

theorem go_short (e : Int) (l : Poly) (c0 c1 : Int) (r : Poly) (hl : l.length ≤ 2)
    (h : pdiv2.go e l c0 c1 = some r) : r = [] := by
  induction l generalizing c0 c1 r with
  | nil =>
    simp only [pdiv2.go] at h
    split at h
    · exact (Option.some.inj h).symm
    · exact absurd h (by simp)
  | cons a l ih =>
    have hl' : l.length < 2 := by simpa using Nat.lt_of_succ_le hl
    simp only [pdiv2.go, if_pos hl'] at h
    split at h
    · exact ih _ _ _ (by omega) h
    · exact absurd h (by simp)

theorem go_spec (e : Int) (l : Poly) (c0 c1 : Int) (r : Poly) (h : pdiv2.go e l c0 c1 = some r) :
    ev τ l = (1 + e * τ ^ 2) * ev τ r + c0 + c1 * τ := by
  induction l generalizing c0 c1 r with
  | nil =>
    simp only [pdiv2.go] at h
    split at h
    next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [← Option.some.inj h, hc.1, hc.2]; simp
    next => exact absurd h (by simp)
  | cons a l ih =>
    simp only [pdiv2.go] at h
    by_cases hl : l.length < 2
    · rw [if_pos hl] at h
      split at h
      next hq =>
        have hq' : a = c0 := by
          have : a - c0 = 0 := by simpa using hq
          omega
        have r0 := go_short e l _ _ _ (by omega) h
        have := ih _ _ _ h
        rw [r0] at this ⊢
        rw [ev_cons, this, hq']
        simp only [ev_nil, Int.cast_zero]; ring
      next => exact absurd h (by simp)
    · rw [if_neg hl] at h
      obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.1 h
      rw [ev_cons, ih _ _ _ h', ev_cons]
      push_cast; ring

theorem pdiv2_spec (e : Int) (p r : Poly) (h : pdiv2 e p = some r) :
    ev τ p = (1 + e * τ ^ 2) * ev τ r := by
  have := go_spec τ e p 0 0 r h
  simpa using this

/-- `n / d` and `n' / d'` differ by a common nonzero factor. -/
def Same (n d n' d' : Poly) : Prop := ∃ k : ℝ, k ≠ 0 ∧ ev τ n = k * ev τ n' ∧ ev τ d = k * ev τ d'

theorem Same.refl (n d : Poly) : Same τ n d n d := ⟨1, one_ne_zero, by simp, by simp⟩

theorem Same.trans {a b c d e f : Poly} (h : Same τ a b c d) (h' : Same τ c d e f) :
    Same τ a b e f := by
  obtain ⟨k, k0, x, y⟩ := h
  obtain ⟨m, m0, u, v⟩ := h'
  exact ⟨k * m, mul_ne_zero k0 m0, by rw [x, u]; ring, by rw [y, v]; ring⟩

theorem stript_same (τ0 : τ ≠ 0) (n d : Poly) : Same τ n d (stript n d).1 (stript n d).2 := by
  induction n, d using stript.induct with
  | case1 n d ih =>
    rw [stript]
    refine Same.trans τ ⟨τ, τ0, ?_, ?_⟩ ih <;> simp
  | case2 n d h =>
    rw [stript]
    · exact Same.refl τ _ _
    · exact h

theorem strip2_same (e : Int) (he : (1 : ℝ) + e * τ ^ 2 ≠ 0) (k : Nat) (n d : Poly) :
    Same τ n d (strip2 k e n d).1 (strip2 k e n d).2 := by
  induction k generalizing n d with
  | zero => exact Same.refl τ _ _
  | succ k ih =>
    rw [strip2]
    split
    next n' d' hn hd =>
      exact Same.trans τ ⟨_, he, pdiv2_spec τ e _ _ hn, pdiv2_spec τ e _ _ hd⟩ (ih n' d')
    next => exact Same.refl τ _ _

theorem content_dvd (p : Poly) : ∀ a ∈ p, pcontent p ∣ a.natAbs := by
  have key : ∀ (l : Poly) (g : Nat), l.foldl (fun g a => Nat.gcd g a.natAbs) g ∣ g ∧
      ∀ a ∈ l, l.foldl (fun g a => Nat.gcd g a.natAbs) g ∣ a.natAbs := by
    intro l
    induction l with
    | nil => intro g; exact ⟨dvd_rfl, fun a ha => absurd ha (by simp)⟩
    | cons b l ih =>
      intro g
      obtain ⟨h1, h2⟩ := ih (Nat.gcd g b.natAbs)
      refine ⟨h1.trans (Nat.gcd_dvd_left _ _), fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact h1.trans (Nat.gcd_dvd_right _ _)
      · exact h2 a ha
  exact (key p 0).2

theorem ev_tdiv (g : Int) (p : Poly) (h : ∀ a ∈ p, g ∣ a) :
    ev τ p = g * ev τ (p.map (·.tdiv g)) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have e : ((a.tdiv g : Int) : ℝ) * g = a := by
      exact_mod_cast Int.tdiv_mul_cancel (h a List.mem_cons_self)
    rw [List.map_cons, ev_cons, ev_cons, ih fun b hb => h b (List.mem_cons_of_mem _ hb), ← e]
    ring

def RfR (a : Rf) (x : ℝ) : Prop := ev τ a.d ≠ 0 ∧ ev τ a.n / ev τ a.d = x

theorem RfR_mk (τ0 : 0 < τ) (τ1 : τ ≤ 1 / 50) (n d : Poly) (hd : ev τ d ≠ 0) :
    RfR τ (Rf.mk' n d) (ev τ n / ev τ d) := by
  unfold Rf.mk'
  dsimp only
  split_ifs with h
  · have : ev τ n = 0 := by rw [← ev_trim, List.isEmpty_iff.1 h, ev_nil]
    exact ⟨by simp, by simp [this]⟩
  have sq : τ ^ 2 ≤ 1 / 2500 := by nlinarith
  have s0 := stript_same τ τ0.ne' (trim n) (trim d)
  have s1 := strip2_same τ 1 (by push_cast; positivity) 20
    (stript (trim n) (trim d)).1 (stript (trim n) (trim d)).2
  have s2 := strip2_same τ (-1) (by push_cast; nlinarith) 20
    (strip2 20 1 (stript (trim n) (trim d)).1 (stript (trim n) (trim d)).2).1
    (strip2 20 1 (stript (trim n) (trim d)).1 (stript (trim n) (trim d)).2).2
  obtain ⟨k, k0, hn', hd'⟩ := (s0.trans τ s1).trans τ s2
  rw [ev_trim] at hn' hd'
  set r := strip2 20 (-1)
    (strip2 20 1 (stript (trim n) (trim d)).1 (stript (trim n) (trim d)).2).1
    (strip2 20 1 (stript (trim n) (trim d)).1 (stript (trim n) (trim d)).2).2 with hr
  have dr : ev τ r.2 ≠ 0 := fun e => hd (by rw [hd', e, mul_zero])
  set g : Int := ((Nat.gcd (pcontent r.1) (pcontent r.2) : ℕ) : ℤ) with hg
  have gn : ∀ a ∈ r.1, g ∣ a := fun a ha => Int.natCast_dvd.2
    ((Nat.gcd_dvd_left _ _).trans (content_dvd _ a ha))
  have gd : ∀ a ∈ r.2, g ∣ a := fun a ha => Int.natCast_dvd.2
    ((Nat.gcd_dvd_right _ _).trans (content_dvd _ a ha))
  have en := ev_tdiv τ g r.1 gn
  have ed := ev_tdiv τ g r.2 gd
  have g0 : (g : ℝ) ≠ 0 := fun e => dr (by rw [ed, e, zero_mul])
  have d0 : ev τ (r.2.map (·.tdiv g)) ≠ 0 := fun e => dr (by rw [ed, e, mul_zero])
  refine ⟨d0, ?_⟩
  show ev τ (r.1.map (·.tdiv g)) / ev τ (r.2.map (·.tdiv g)) = ev τ n / ev τ d
  rw [hn', hd', en, ed, mul_div_mul_left _ _ k0, mul_div_mul_left _ _ g0]

/-! ### Signs -/

noncomputable def tailB : Poly → ℝ
  | [] => 0
  | b :: l => (|(b : ℝ)| + tailB l) / 50

theorem abs_tail (τ0 : 0 < τ) (τ1 : τ ≤ 1 / 50) (l : Poly) : |τ * ev τ l| ≤ tailB l := by
  induction l with
  | nil => simp [tailB]
  | cons b l ih =>
    rw [abs_mul, abs_of_pos τ0, ev_cons, tailB]
    have h : |(b : ℝ) + τ * ev τ l| ≤ |(b : ℝ)| + tailB l :=
      (abs_add_le _ _).trans (by linarith)
    calc τ * |(b : ℝ) + τ * ev τ l| ≤ (1 / 50) * (|(b : ℝ)| + tailB l) :=
          mul_le_mul τ1 h (abs_nonneg _) (by norm_num)
      _ = _ := by ring

theorem tail_fold (l : Poly) (s p : Nat) (p0 : 0 < p) :
    let r := l.foldl (fun (acc : Nat × Nat) b => (acc.1 * 50 + b.natAbs, acc.2 * 50)) (s, p)
    0 < r.2 ∧ (r.1 : ℝ) / r.2 = s / p + tailB l / p := by
  induction l generalizing s p with
  | nil => simp [tailB, p0]
  | cons b l ih =>
    have := ih (s * 50 + b.natAbs) (p * 50) (by omega)
    refine ⟨this.1, this.2.trans ?_⟩
    have p0' : (p : ℝ) ≠ 0 := by exact_mod_cast p0.ne'
    have ab : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by
      rw [← Int.cast_abs]; exact Nat.cast_natAbs b
    rw [tailB]
    push_cast [ab]
    field_simp
    ring

theorem psign_spec (τ0 : 0 < τ) (τ1 : τ ≤ 1 / 50) (p : Poly) (v : Int) (h : psign p = some v) :
    (v = 1 ∧ 0 < ev τ p) ∨ (v = -1 ∧ ev τ p < 0) ∨ (v = 0 ∧ ev τ p = 0) := by
  induction p with
  | nil =>
    simp only [psign, Option.some.injEq] at h
    exact Or.inr (Or.inr ⟨h.symm, rfl⟩)
  | cons a l ih =>
    by_cases a0 : a = 0
    · subst a0
      rw [psign] at h
      rcases ih h with ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩
      · exact Or.inl ⟨e, by simpa using mul_pos τ0 k⟩
      · exact Or.inr (Or.inl ⟨e, by simpa using mul_neg_of_pos_of_neg τ0 k⟩)
      · exact Or.inr (Or.inr ⟨e, by simp [k]⟩)
    rw [psign] at h
    swap
    · exact a0
    dsimp only at h
    split_ifs at h with big
    have va : a.sign = v := Option.some.inj h
    obtain ⟨P0, eq⟩ := tail_fold l 0 1 one_pos
    set r := l.foldl (fun (acc : Nat × Nat) b => (acc.1 * 50 + b.natAbs, acc.2 * 50)) (0, 1)
    have P0' : (0 : ℝ) < r.2 := by exact_mod_cast P0
    have ab : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
      rw [← Int.cast_abs]; exact Nat.cast_natAbs a
    have B : tailB l < |(a : ℝ)| := by
      have e : (r.1 : ℝ) / r.2 = tailB l := by simpa using eq
      rw [← e, div_lt_iff₀ P0', ← ab]
      exact_mod_cast big
    have T := abs_le.1 ((abs_tail τ τ0 τ1 l).trans le_rfl)
    rcases lt_or_gt_of_ne a0 with c | c
    · have c' : (a : ℝ) < 0 := by exact_mod_cast c
      rw [abs_of_neg c'] at B
      refine Or.inr (Or.inl ⟨by rw [← va, Int.sign_eq_neg_one_of_neg c], ?_⟩)
      rw [ev_cons]; linarith [T.2]
    · have c' : (0 : ℝ) < a := by exact_mod_cast c
      rw [abs_of_pos c'] at B
      refine Or.inl ⟨by rw [← va, Int.sign_eq_one_of_pos c], ?_⟩
      rw [ev_cons]; linarith [T.1]

theorem rfSound (τ0 : 0 < τ) (τ1 : τ ≤ 1 / 50) : Sound rfOps (RfR τ) where
  fn hx hy := hx.2.symm.trans hy.2
  ofFrac n d hd := by
    have d0 : ev τ [(d : Int)] ≠ 0 := by simpa using hd
    have := RfR_mk τ τ0 τ1 [n] [(d : Int)] d0
    simp only [ev_cons, ev_nil, mul_zero, add_zero, Int.cast_natCast] at this
    exact this
  add := by
    rintro a b x y ⟨a0, rfl⟩ ⟨b0, rfl⟩
    show RfR τ (if a.d == b.d then _ else _) _
    split_ifs with h
    · have e : a.d = b.d := by simpa using h
      have := RfR_mk τ τ0 τ1 (padd a.n b.n) a.d a0
      rw [ev_padd, add_div] at this
      rwa [← e]
    · have := RfR_mk τ τ0 τ1 (padd (pmul a.n b.d) (pmul b.n a.d)) (pmul a.d b.d)
        (by rw [ev_pmul]; exact mul_ne_zero a0 b0)
      rw [ev_padd, ev_pmul, ev_pmul, ev_pmul, mul_comm (ev τ b.n)] at this
      rwa [div_add_div _ _ a0 b0]
  sub := by
    rintro a b x y ⟨a0, rfl⟩ ⟨b0, rfl⟩
    show RfR τ (if a.d == b.d then _ else _) _
    split_ifs with h
    · have e : a.d = b.d := by simpa using h
      have := RfR_mk τ τ0 τ1 (padd a.n (pneg b.n)) a.d a0
      rw [ev_padd, ev_pneg, ← sub_eq_add_neg, sub_div] at this
      rwa [← e]
    · have := RfR_mk τ τ0 τ1 (padd (pmul a.n b.d) (pneg (pmul b.n a.d))) (pmul a.d b.d)
        (by rw [ev_pmul]; exact mul_ne_zero a0 b0)
      rw [ev_padd, ev_pneg, ev_pmul, ev_pmul, ev_pmul, mul_comm (ev τ b.n),
        ← sub_eq_add_neg] at this
      rwa [div_sub_div _ _ a0 b0]
  mul := by
    rintro a b x y ⟨a0, rfl⟩ ⟨b0, rfl⟩
    have := RfR_mk τ τ0 τ1 (pmul a.n b.n) (pmul a.d b.d)
      (by rw [ev_pmul]; exact mul_ne_zero a0 b0)
    rw [ev_pmul, ev_pmul] at this
    rwa [div_mul_div_comm]
  div := by
    rintro a b x y ⟨a0, rfl⟩ ⟨b0, rfl⟩ y0
    have bn : ev τ b.n ≠ 0 := fun e => y0 (by rw [e, zero_div])
    have := RfR_mk τ τ0 τ1 (pmul a.n b.d) (pmul a.d b.n)
      (by rw [ev_pmul]; exact mul_ne_zero a0 bn)
    rw [ev_pmul, ev_pmul] at this
    rwa [div_div_div_eq]
  le0 := by
    rintro a x v ⟨d0, rfl⟩ h
    have h' : (do
        let sn ← psign a.n
        let sd ← psign a.d
        if sd == 0 then none else some (decide (sn * sd ≤ 0))) = some v := h
    obtain ⟨sn, hn, h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨sd, hd, h'⟩ := Option.bind_eq_some_iff.1 h'
    split_ifs at h' with z
    have ev' := Option.some.inj h'
    rw [← ev', decide_eq_true_iff]
    have D := psign_spec τ τ0 τ1 a.d sd hd
    have N := psign_spec τ τ0 τ1 a.n sn hn
    rcases D with ⟨e, D⟩ | ⟨e, D⟩ | ⟨e, D⟩
    · rw [e, mul_one, div_le_iff₀ D, zero_mul]
      rcases N with ⟨f, N⟩ | ⟨f, N⟩ | ⟨f, N⟩ <;> rw [f] <;> constructor <;> intro <;>
        first | omega | linarith
    · rw [e, div_le_iff_of_neg D, zero_mul]
      rcases N with ⟨f, N⟩ | ⟨f, N⟩ | ⟨f, N⟩ <;> rw [f] <;> constructor <;> intro <;>
        first | omega | linarith
    · exact absurd D d0

/-! ### The small tilts -/

theorem mu_le_small (chk : check rfOps angleSym = true) (z : ℝ × ℝ) (c s : ℝ) (τ0 : 0 < τ)
    (τ1 : τ ≤ 1 / 50) (hc : c = (1 - τ ^ 2) / (1 + τ ^ 2)) (hs : s = 2 * τ / (1 + τ ^ 2)) :
    mu (openSq 1 z c s) ≤ 1 := by
  set g : Sq := { c := c, s := s, a := 1, sig := 1, ntan := 1 } with hg
  have t1 : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  have sq : τ ^ 2 ≤ 1 / 2500 := by nlinarith
  have s0 : 0 < s := by rw [hs]; positivity
  have sc : s ≤ c := by
    rw [hs, hc]; exact div_le_div_of_nonneg_right (by nlinarith) t1.le
  have c1 : c ≤ 1 := by
    rw [hc, div_le_one t1]; nlinarith
  have unit : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs]; field_simp; ring
  have eoff : g.off = 0 := by
    simp [Sq.off, hg]
  have G : g.Good := by
    constructor
    · exact s0
    · exact sc
    · exact unit
    · exact one_pos
    · exact le_rfl
    · exact le_rfl
    · exact Nat.one_le_iff_ne_zero.2 one_ne_zero
    · rw [eoff]; norm_num
    · show c * 1 - 1 ≤ 0
      linarith
    · have : g.c * g.a ≤ 1 := by show c * 1 ≤ 1; linarith
      unfold Sq.tp; linarith
  have rel : AngRel (RfR τ) angleSym g := by
    have d1 : ev τ [1, 0, 1] ≠ 0 := by
      have e : ev τ [1, 0, 1] = 1 + τ ^ 2 := by simp; ring
      rw [e]; exact t1.ne'
    have d2 : ev τ [1] ≠ 0 := by simp
    refine ⟨?_, ?_, ?_, ?_, rfl⟩
    · have := RfR_mk τ τ0 τ1 [1, 0, -1] [1, 0, 1] d1
      have e : g.c = ev τ [1, 0, -1] / ev τ [1, 0, 1] := by
        show c = _
        rw [hc]; simp only [ev_cons, ev_nil]; push_cast; ring
      rw [e]; exact this
    · have := RfR_mk τ τ0 τ1 [0, 2] [1, 0, 1] d1
      have e : g.s = ev τ [0, 2] / ev τ [1, 0, 1] := by
        show s = _
        rw [hs]; simp only [ev_cons, ev_nil]; push_cast; ring
      rw [e]; exact this
    · have := RfR_mk τ τ0 τ1 [1] [1] d2
      have e : g.a = ev τ [1] / ev τ [1] := by
        show (1 : ℝ) = _
        simp
      rw [e]; exact this
    · have := RfR_mk τ τ0 τ1 [1] [1] d2
      have e : g.sig = ev τ [1] / ev τ [1] := by
        show (1 : ℝ) = _
        simp
      rw [e]; exact this
  have V : Vertex g := fun t x1 x2 y => check_sim (rfSound τ τ0 τ1) rel G chk t x1 x2 y
  have sa : g.sig * g.a = 1 := by show (1 : ℝ) * 1 = 1; ring
  have wd : g.a * (g.c + g.s) < 2 := by
    show 1 * (c + s) < 2
    nlinarith [sq_nonneg (c - s)]
  refine mu_le_of_vertex G V sa wd z c s unit ?_
  have e1 : c * g.c + s * g.s = 1 := by
    show c * c + s * s = 1
    linear_combination unit
  have e2 : s * g.c - c * g.s = 0 := by
    show s * c - c * s = 0
    ring
  rw [e1, e2]; simp [hg]

end SquareCover.Layer.Side
