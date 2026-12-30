/-
  The computable vertex check of `Check.lean` is sound: whatever number type it runs on, a positive
  answer gives the vertex conditions of `Real.lean` for the real values.
-/
import SquareCover.Layer.Side.Check
import SquareCover.Layer.Side.Real

namespace SquareCover.Layer.Side

variable {α : Type}

/-- `R a x`: the number `a` of the checker stands for the real number `x`. -/
structure Sound (o : Ops α) (R : α → ℝ → Prop) : Prop where
  fn : ∀ {a x y}, R a x → R a y → x = y
  ofFrac : ∀ (n : Int) (d : Nat), d ≠ 0 → R (o.ofFrac n d) ((n : ℝ) / d)
  add : ∀ {a b x y}, R a x → R b y → R (o.add a b) (x + y)
  sub : ∀ {a b x y}, R a x → R b y → R (o.sub a b) (x - y)
  mul : ∀ {a b x y}, R a x → R b y → R (o.mul a b) (x * y)
  div : ∀ {a b x y}, R a x → R b y → y ≠ 0 → R (o.div a b) (x / y)
  le0 : ∀ {a x v}, R a x → o.le0 a = some v → (v = true ↔ x ≤ 0)

/-- The angle data of the checker stands for the real angle `h`. -/
structure AngRel (R : α → ℝ → Prop) (g : Ang α) (h : Sq) : Prop where
  c : R g.c h.c
  s : R g.s h.s
  a : R g.a h.a
  sig : R g.sig h.sig
  ntan : g.ntan = h.ntan

structure GeoRel (R : α → ℝ → Prop) (q : Geo α) (h : Sq) : Prop where
  as_ : R q.as_ (h.s * h.a)
  ac : R q.ac (h.c * h.a)
  T : R q.T h.T
  off : R q.off h.off
  sc : R q.sc h.sc
  ss : R q.ss h.ss
  scn : R q.scn h.scn
  Ts : R q.Ts h.Ts
  slL : R q.slL (-(h.c / h.s))
  slR : R q.slR (h.s / h.c)
  tp : R q.tp h.tp
  tang : List.Forall₂ R q.tang h.tang
  tb : List.Forall₂ R q.tb h.tb

variable {o : Ops α} {R : α → ℝ → Prop} (hs : Sound o R)
include hs

namespace Sound

theorem nat (n : Nat) : R (Side.nat o n) n := by
  have := hs.ofFrac n 1 one_ne_zero
  simpa [Side.nat] using this

theorem zero : R (Side.nat o 0) 0 := by simpa using hs.nat 0
theorem one : R (Side.nat o 1) 1 := by simpa using hs.nat 1

theorem frac (n d : Nat) (hd : d ≠ 0) : R (o.ofFrac n d) ((n : ℝ) / d) := by
  simpa using hs.ofFrac n d hd

theorem neg {a x} (h : R a x) : R (Side.neg o a) (-x) := by
  have := hs.sub hs.zero h
  simpa [Side.neg] using this

theorem leq {a b x y v} (ha : R a x) (hb : R b y) (h : Side.leq o a b = some v) :
    (v = true ↔ x ≤ y) := by
  rw [hs.le0 (hs.sub ha hb) h, sub_nonpos]

theorem lth {a b x y v} (ha : R a x) (hb : R b y) (h : Side.lth o a b = some v) :
    (v = true ↔ x < y) := by
  unfold Side.lth at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
  have := hs.le0 (hs.sub hb ha) hw
  rw [sub_nonpos] at this
  cases w <;> simp_all

theorem mn {a b m x y} (ha : R a x) (hb : R b y) (h : Side.mn o a b = some m) : R m (min x y) := by
  unfold Side.mn at h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
  have := hs.leq ha hb hv
  cases v
  · have n : ¬ x ≤ y := fun c => Bool.false_ne_true (this.2 c)
    rw [min_eq_right (not_le.1 n).le]; exact hb
  · rw [min_eq_left (this.1 rfl)]; exact ha

/-- A successful comparison decides the real `if`. -/
theorem ite_leq {β : Type} {a b x y} (ha : R a x) (hb : R b y) {t f : Option β} {r : β}
    (h : (Side.leq o a b).bind (fun v => if v = true then t else f) = some r) :
    (x ≤ y ∧ t = some r) ∨ (¬ x ≤ y ∧ f = some r) := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  have := hs.leq ha hb hv
  cases v
  · exact Or.inr ⟨fun c => Bool.false_ne_true (this.2 c), by simpa using h⟩
  · exact Or.inl ⟨this.1 rfl, by simpa using h⟩

end Sound

variable {g : Ang α} {h : Sq} (hg : AngRel R g h)
include hg

theorem geo_sim {q : Geo α} (hn : 1 ≤ h.ntan) (hc : h.c ≠ 0) (hs0 : h.s ≠ 0)
    (e : geo o g = some q) : GeoRel R q h := by
  unfold geo at e
  have Rss : R (o.mul g.s g.sig) h.ss := hs.mul hg.s hg.sig
  have Roff : R (o.mul (o.mul (o.sub g.a g.sig) (o.add g.c g.s)) (o.ofFrac 1 2)) h.off := by
    have := hs.mul (hs.mul (hs.sub hg.a hg.sig) (hs.add hg.c hg.s)) (hs.ofFrac 1 2 two_ne_zero)
    simpa [Sq.off] using this
  have Rz0 : R (o.sub (o.ofFrac 1 4) (o.mul (o.mul (o.sub g.a g.sig) (o.add g.c g.s))
      (o.ofFrac 1 2))) h.z0 := by
    have := hs.sub (hs.ofFrac 1 4 (by norm_num)) Roff
    simpa [Sq.z0] using this
  have hn' : g.ntan ≠ 0 := by rw [hg.ntan]; omega
  have key : ∀ tang : List α, List.Forall₂ R tang h.tang →
      List.Forall₂ R (List.zipWith (fun a b => o.mul (o.add a b) (o.ofFrac 1 2)) tang tang.tail)
        h.tb := by
    intro tang ht
    have half : R (o.ofFrac 1 2) (1 / 2) := by simpa using hs.ofFrac 1 2 two_ne_zero
    have zw : ∀ {l1 : List α} {l1' : List ℝ} {l2 : List α} {l2' : List ℝ},
        List.Forall₂ R l1 l1' → List.Forall₂ R l2 l2' →
        List.Forall₂ R (List.zipWith (fun a b => o.mul (o.add a b) (o.ofFrac 1 2)) l1 l2)
          (List.zipWith (fun a b => (a + b) * (1 / 2)) l1' l2') := by
      intro l1 l1' l2 l2' h1
      induction h1 generalizing l2 l2' with
      | nil => simp
      | cons r _ ih =>
        intro h2
        cases h2 with
        | nil => simp
        | cons r' h2 =>
          exact List.Forall₂.cons (hs.mul (hs.add r r') half) (ih h2)
    refine zw ht ?_
    simpa only [List.drop_one] using List.forall₂_drop 1 ht
  have mk : ∀ tang : List α, List.Forall₂ R tang h.tang →
      q = { as_ := o.mul g.s g.a, ac := o.mul g.c g.a
            T := o.add (o.mul g.s g.a) (o.mul g.c g.a)
            off := o.mul (o.mul (o.sub g.a g.sig) (o.add g.c g.s)) (o.ofFrac 1 2)
            sc := o.mul g.s g.c, ss := o.mul g.s g.sig, scn := o.mul g.c g.sig
            Ts := o.add (o.mul g.s g.sig) (o.mul g.c g.sig)
            slL := neg o (o.div g.c g.s), slR := o.div g.s g.c
            tp := o.sub (o.mul g.c g.a) (o.mul g.s g.a), tang := tang
            tb := List.zipWith (fun a b => o.mul (o.add a b) (o.ofFrac 1 2)) tang tang.tail } →
      GeoRel R q h := by
    rintro tang ht rfl
    exact
      { as_ := hs.mul hg.s hg.a
        ac := hs.mul hg.c hg.a
        T := hs.add (hs.mul hg.s hg.a) (hs.mul hg.c hg.a)
        off := Roff
        sc := hs.mul hg.s hg.c
        ss := Rss
        scn := hs.mul hg.c hg.sig
        Ts := hs.add Rss (hs.mul hg.c hg.sig)
        slL := hs.neg (hs.div hg.c hg.s hs0)
        slR := hs.div hg.s hg.c hc
        tp := hs.sub (hs.mul hg.c hg.a) (hs.mul hg.s hg.a)
        tang := ht
        tb := key tang ht }
  simp only [Option.pure_def, Option.bind_eq_bind] at e
  obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 e
  have hv' := hs.leq Rss Rz0 hv
  cases v
  · have n : ¬ h.ss ≤ h.z0 := fun c => Bool.false_ne_true (hv'.2 c)
    simp only [Bool.false_eq_true, if_false, Option.bind_some, Option.some.injEq] at e
    refine mk _ ?_ e.symm
    rw [Sq.tang, if_neg n, ← hg.ntan]
    refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun i _ => ?_))
    exact hs.add Rz0 (hs.mul (hs.sub Rss Rz0) (hs.frac i g.ntan hn'))
  · have p : h.ss ≤ h.z0 := hv'.1 rfl
    simp only [if_true, Option.bind_some, Option.some.injEq] at e
    refine mk [] ?_ e.symm
    rw [Sq.tang, if_pos p]
    exact List.Forall₂.nil

variable {q : Geo α} (hq : GeoRel R q h)
include hq
omit hg

theorem lo_sim {t x v} (ht : R t x) (e : lo o q t = some v) : R v (h.lo x) := by
  unfold lo at e
  simp only [Option.pure_def, Option.bind_eq_bind] at e
  rcases hs.ite_leq ht hs.zero e with ⟨c, e⟩ | ⟨c, e⟩ <;> cases e
  · rw [Sq.lo, if_pos c]; exact hs.mul hq.slL ht
  · rw [Sq.lo, if_neg c]; exact hs.mul hq.slR ht

theorem hi_sim {t x v} (ht : R t x) (e : hi o q t = some v) : R v (h.hi x) := by
  unfold hi at e
  simp only [Option.pure_def, Option.bind_eq_bind] at e
  rcases hs.ite_leq ht hq.tp e with ⟨c, e⟩ | ⟨c, e⟩ <;> cases e
  · rw [Sq.hi, if_pos c]; exact hs.add hq.T (hs.mul (hs.sub ht hq.tp) hq.slR)
  · rw [Sq.hi, if_neg c]; exact hs.add hq.T (hs.mul (hs.sub ht hq.tp) hq.slL)

include hg in
theorem wid_sim (G : h.sc ≠ 0) (gc : h.c ≠ 0) (pos : ∀ z, 0 < z → z < h.T →
      0 ≤ min (min (z / h.sc) (h.a / h.c)) ((h.T - z) / h.sc))
    (zero : ∀ z, z ≤ 0 ∨ h.T ≤ z → h.wid z = 0) {z x w} (hz : R z x) (e : wid o g q z = some w) :
    (w = none → h.wid x = 0) ∧ (∀ m, w = some m → R m (h.wid x)) := by
  unfold wid at e
  simp only [Option.pure_def, Option.bind_eq_bind] at e
  rcases hs.ite_leq hz hs.zero e with ⟨c, e⟩ | ⟨c, e⟩
  · cases e
    exact ⟨fun _ => zero _ (Or.inl c), fun m c => by cases c⟩
  rcases hs.ite_leq hq.T hz e with ⟨d, e⟩ | ⟨d, e⟩
  · cases e
    exact ⟨fun _ => zero _ (Or.inr d), fun m c => by cases c⟩
  obtain ⟨m1, h1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨m2, h2, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  have r1 := hs.mn (hs.div hz hq.sc G) (hs.div hg.a hg.c gc) h1
  have r2 := hs.mn r1 (hs.div (hs.sub hq.T hz) hq.sc G) h2
  refine ⟨fun c => (Option.some_ne_none _ c).elim, fun m e => ?_⟩
  cases e
  rw [Sq.wid, max_eq_right (pos x (not_le.1 c) (not_le.1 d))]
  exact r2

omit hq

theorem Lam_sim {z x v} (hz : R z x) (e : Lam o z = some v) : R v (LamR x) := by
  have k0 : R (o.ofFrac 0 4) 0 := by simpa using hs.ofFrac 0 4 (by norm_num)
  have k1 : R (o.ofFrac 1 4) (1 / 4) := by simpa using hs.ofFrac 1 4 (by norm_num)
  have k2 : R (o.ofFrac 2 4) (1 / 2) := by
    have := hs.ofFrac 2 4 (by norm_num)
    norm_num at this ⊢; exact this
  have k3 : R (o.ofFrac 3 4) (3 / 4) := by simpa using hs.ofFrac 3 4 (by norm_num)
  have k4 : R (o.ofFrac 4 4) 1 := by
    have := hs.ofFrac 4 4 (by norm_num)
    norm_num at this ⊢; exact this
  have k5 : R (o.ofFrac 5 4) (5 / 4) := by simpa using hs.ofFrac 5 4 (by norm_num)
  have w1 : ∀ n : Int, R (o.ofFrac n 1) n := fun n => by simpa using hs.ofFrac n 1 one_ne_zero
  have w4 : ∀ n : Int, R (o.ofFrac n 4) ((n : ℝ) / 4) := fun n => by
    simpa using hs.ofFrac n 4 (by norm_num)
  have cl0 : ∀ l : ℝ, x ≤ l → cl x l = 0 := fun l c =>
    max_eq_left ((min_le_left _ _).trans (by linarith))
  have cl1 : ∀ l : ℝ, l + 1 / 4 ≤ x → cl x l = 1 / 4 := fun l c => by
    rw [cl, min_eq_right (by linarith), max_eq_right (by norm_num)]
  have cl2 : ∀ l : ℝ, l ≤ x → x ≤ l + 1 / 4 → cl x l = x - l := fun l c d => by
    rw [cl, min_eq_left (by linarith), max_eq_right (by linarith)]
  have A0 := hs.zero
  unfold Lam at e
  simp only [lamW, Lam.go, Option.pure_def, Option.bind_eq_bind, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_add, Nat.reduceAdd] at e
  unfold LamR
  rcases hs.ite_leq hz k0 e with ⟨c0, e⟩ | ⟨c0, e⟩
  · cases e
    rw [cl0 0 c0, cl0 (1 / 4) (by linarith), cl0 (1 / 2) (by linarith), cl0 (3 / 4) (by linarith),
      cl0 1 (by linarith)]
    simpa using A0
  rcases hs.ite_leq hz k1 e with ⟨c1, e⟩ | ⟨c1, e⟩
  · cases e
    rw [cl2 0 (by linarith) (by linarith), cl0 (1 / 4) c1, cl0 (1 / 2) (by linarith),
      cl0 (3 / 4) (by linarith), cl0 1 (by linarith)]
    have := hs.add A0 (hs.mul (w1 6756) (hs.sub hz k0))
    norm_num at this ⊢
    exact this
  have A1 := hs.add A0 (w4 6756)
  rcases hs.ite_leq hz k1 e with ⟨c1', e⟩ | ⟨_, e⟩
  · exact absurd c1' c1
  rcases hs.ite_leq hz k2 e with ⟨c2, e⟩ | ⟨c2, e⟩
  · cases e
    rw [cl1 0 (by linarith), cl2 (1 / 4) (by linarith) (by linarith), cl0 (1 / 2) c2,
      cl0 (3 / 4) (by linarith), cl0 1 (by linarith)]
    have := hs.add A1 (hs.mul (w1 6438) (hs.sub hz k1))
    norm_num at this ⊢
    exact this
  have A2 := hs.add A1 (w4 6438)
  rcases hs.ite_leq hz k2 e with ⟨c2', e⟩ | ⟨_, e⟩
  · exact absurd c2' c2
  rcases hs.ite_leq hz k3 e with ⟨c3, e⟩ | ⟨c3, e⟩
  · cases e
    rw [cl1 0 (by linarith), cl1 (1 / 4) (by linarith), cl2 (1 / 2) (by linarith) (by linarith),
      cl0 (3 / 4) c3, cl0 1 (by linarith)]
    have := hs.add A2 (hs.mul (w1 3662) (hs.sub hz k2))
    norm_num at this ⊢
    exact this
  have A3 := hs.add A2 (w4 3662)
  rcases hs.ite_leq hz k3 e with ⟨c3', e⟩ | ⟨_, e⟩
  · exact absurd c3' c3
  rcases hs.ite_leq hz k4 e with ⟨c4, e⟩ | ⟨c4, e⟩
  · cases e
    rw [cl1 0 (by linarith), cl1 (1 / 4) (by linarith), cl1 (1 / 2) (by linarith),
      cl2 (3 / 4) (by linarith) (by linarith), cl0 1 c4]
    have := hs.add A3 (hs.mul (w1 5000) (hs.sub hz k3))
    norm_num at this ⊢
    exact this
  have A4 := hs.add A3 (w4 5000)
  rcases hs.ite_leq hz k4 e with ⟨c4', e⟩ | ⟨_, e⟩
  · exact absurd c4' c4
  rcases hs.ite_leq hz k5 e with ⟨c5, e⟩ | ⟨c5, e⟩
  · cases e
    rw [cl1 0 (by linarith), cl1 (1 / 4) (by linarith), cl1 (1 / 2) (by linarith),
      cl1 (3 / 4) (by linarith), cl2 1 (by linarith) (by linarith)]
    have := hs.add A4 (hs.mul (w1 6816) (hs.sub hz k4))
    norm_num at this ⊢
    exact this
  have A5 := hs.add A4 (w4 6816)
  cases e
  rw [cl1 0 (by linarith), cl1 (1 / 4) (by linarith), cl1 (1 / 2) (by linarith),
    cl1 (3 / 4) (by linarith), cl1 1 (by linarith)]
  norm_num at A5 ⊢
  exact A5

omit hs in
theorem forall₂_pick {β γ : Type} {P : β → γ → Prop} {l : List β} {l' : List γ}
    (hl : List.Forall₂ P l l') {y : γ} (m : y ∈ l') : ∃ a ∈ l, P a y := by
  induction hl with
  | nil => cases m
  | cons r _ ih =>
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨a, ha, ra⟩ := ih m
      exact ⟨a, List.mem_cons_of_mem _ ha, ra⟩

/-! ### The values of `G` -/

omit hg

section
variable (G : h.Good)
include G

theorem sq_wid_zero (z : ℝ) (hz : z ≤ 0 ∨ h.T ≤ z) : h.wid z = 0 := by
  refine max_eq_left ?_
  rcases hz with hz | hz
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans
      (div_nonpos_of_nonpos_of_nonneg hz G.sc0.le))
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) G.sc0.le)

theorem sq_wid_pos (z : ℝ) (z1 : 0 < z) (z2 : z < h.T) :
    0 ≤ min (min (z / h.sc) (h.a / h.c)) ((h.T - z) / h.sc) :=
  le_min (le_min (div_nonneg z1.le G.sc0.le) (div_pos G.a0 G.c0).le)
    (div_nonneg (by linarith) G.sc0.le)

include hg hq

theorem hsum_sim {y0 y} (hy : R y0 y) (l : List (Nat × Int)) {acc x v} (ha : R acc x)
    (e : hsum o g q y0 l acc = some v) :
    R v (x + (l.map fun p => (p.2 : ℝ) * h.wid ((p.1 : ℝ) / 4 - y)).sum) := by
  induction l generalizing acc x with
  | nil => simp only [hsum, Option.some.injEq] at e; subst e; simpa using ha
  | cons p l ih =>
    simp only [hsum, Option.bind_eq_bind] at e
    obtain ⟨w, hw, e⟩ := Option.bind_eq_some_iff.1 e
    have rz : R (o.sub (o.ofFrac p.1 4) y0) ((p.1 : ℝ) / 4 - y) := by
      have := hs.sub (hs.ofFrac p.1 4 (by norm_num)) hy
      simpa using this
    have W := wid_sim hs hg hq G.sc0.ne' G.c0.ne' (sq_wid_pos hs G) (sq_wid_zero hs G) rz hw
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    cases w with
    | none =>
      have := ih ha e
      rw [W.1 rfl, mul_zero, add_zero]; exact this
    | some w =>
      have r1 : R (o.ofFrac p.2 1) (p.2 : ℝ) := by simpa using hs.ofFrac p.2 1 one_ne_zero
      exact ih (hs.add ha (hs.mul r1 (W.2 w rfl))) e

omit G

theorem minList_sim {l : List α} {l' : List ℝ} (hl : List.Forall₂ R l l') {b x v} (hb : R b x)
    (e : minList o b l = some v) : R v (l'.foldl min x) := by
  induction hl generalizing b x with
  | nil => simp only [minList, Option.some.injEq] at e; subst e; exact hb
  | cons r _ ih =>
    simp only [minList, Option.bind_eq_bind] at e
    obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 e
    exact ih (hs.mn hb r hm) e

theorem aneg_sim {y0 y v} (hy : R y0 y) (G : h.Good) (e : aneg o g q y0 = some v) :
    R v (h.aneg (3 / 2 - h.off - y)) := by
  have rz : R (o.sub (o.sub (o.ofFrac 3 2) q.off) y0) (3 / 2 - h.off - y) := by
    have := hs.sub (hs.sub (hs.ofFrac 3 2 two_ne_zero) hq.off) hy
    simpa using this
  have W : R (Side.nat o 10000) 10000 := by simpa using hs.nat 10000
  have sig2 : R (o.mul g.sig g.sig) (h.sig ^ 2) := by rw [sq]; exact hs.mul hg.sig hg.sig
  have two : R (o.mul (Side.nat o 2) q.sc) (2 * h.sc) := by
    have := hs.mul (hs.nat 2) hq.sc
    simpa using this
  have two0 : (2 * h.sc) ≠ 0 := mul_ne_zero two_ne_zero G.sc0.ne'
  unfold aneg at e
  simp only [Option.pure_def, Option.bind_eq_bind] at e
  unfold Sq.aneg
  rcases hs.ite_leq rz hs.zero e with ⟨c1, e⟩ | ⟨c1, e⟩
  · cases e; rw [if_pos c1]; exact hs.zero
  rw [if_neg c1]
  rcases hs.ite_leq hq.Ts rz e with ⟨c2, e⟩ | ⟨c2, e⟩
  · cases e; rw [if_pos c2]; exact hs.neg (hs.mul W sig2)
  rw [if_neg c2]
  rcases hs.ite_leq rz hq.ss e with ⟨c3, e⟩ | ⟨c3, e⟩
  · rw [if_pos c3]
    have vk : ∀ {a x}, R a x → R (o.sub (o.div (o.mul a a) (o.mul (Side.nat o 2) q.sc))
        (o.div (o.mul a (o.sub (o.sub (o.ofFrac 3 2) q.off) y0)) q.sc))
        (h.tline x (3 / 2 - h.off - y)) := fun r =>
      hs.sub (hs.div (hs.mul r r) two two0) (hs.div (hs.mul r rz) hq.sc G.sc0.ne')
    have maps : ∀ {l : List α} {l' : List ℝ}, List.Forall₂ R l l' →
        List.Forall₂ R (l.map fun zk => o.sub (o.div (o.mul zk zk) (o.mul (Side.nat o 2) q.sc))
          (o.div (o.mul zk (o.sub (o.sub (o.ofFrac 3 2) q.off) y0)) q.sc))
          (l'.map fun zk => h.tline zk (3 / 2 - h.off - y)) := by
      intro l l' hl
      induction hl with
      | nil => exact List.Forall₂.nil
      | cons r _ ih => exact List.Forall₂.cons (vk r) ih
    have ht := hq.tang
    unfold Sq.tmin
    revert e ht
    generalize q.tang = l
    generalize h.tang = l'
    intro e ht
    cases ht with
    | nil => simp at e
    | cons r ht =>
      simp only [List.map_cons] at e ⊢
      obtain ⟨m, hm, e⟩ := Option.map_eq_some_iff.1 e
      subst e
      exact hs.mul W (minList_sim hs hg hq (maps ht) (vk r) hm)
  rw [if_neg c3]
  rcases hs.ite_leq rz hq.scn e with ⟨c4, e⟩ | ⟨c4, e⟩
  · cases e; rw [if_pos c4]
    have a1 : R (o.div (o.mul q.ss q.ss) (o.mul (Side.nat o 2) q.sc)) (h.ss ^ 2 / (2 * h.sc)) := by
      rw [sq]; exact hs.div (hs.mul hq.ss hq.ss) two two0
    exact hs.neg (hs.mul W (hs.add a1 (hs.div (hs.mul (hs.sub rz hq.ss) hg.sig) hg.c G.c0.ne')))
  · cases e; rw [if_neg c4]
    have r := hs.sub hq.Ts rz
    have a1 := hs.div (hs.mul r r) two two0
    rw [← sq] at a1
    exact hs.mul W (hs.sub a1 sig2)

theorem base_sim {y0 y v} (hy : R y0 y) (G : h.Good) (e : base o g q y0 = some v) :
    R v (h.base y) := by
  simp only [base, Option.bind_eq_bind] at e
  obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
  have := hsum_sim hs hg hq G hy layW (aneg_sim hs hg hq hy G ha) e
  have eq : h.base y = h.aneg (3 / 2 - h.off - y)
      + (layW.map fun p => (p.2 : ℝ) * h.wid ((p.1 : ℝ) / 4 - y)).sum := by
    simp only [Sq.base, Sq.hmass, layW, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
    ring
  rw [eq]; exact this

theorem vline_sim {t x y0 y v} (ht : R t x) (hy : R y0 y) (e : vline o q t y0 = some v) :
    R v (h.vline x y) := by
  simp only [vline, Option.pure_def, Option.bind_eq_bind] at e
  obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨w, hw, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  exact hs.sub (Lam_sim hs (hs.add hy (hi_sim hs hq ht ha)) hu)
    (Lam_sim hs (hs.add hy (lo_sim hs hq ht hb)) hw)

/-- A successful check of a point gives `G ≤ 0` there. -/
theorem vert_sim (G : h.Good) {t x y0 y two} (ht : R t x) (hy : R y0 y)
    (y1 : -h.T ≤ y) (y2 : y ≤ 5 / 4)
    (e : vert o g q (Side.neg o q.T) (o.ofFrac 5 4) t y0 two = some true) : h.G two x y ≤ 0 := by
  have rlo := hs.neg hq.T
  have rhi : R (o.ofFrac 5 4) (5 / 4) := by simpa using hs.ofFrac 5 4 (by norm_num)
  unfold vert at e
  simp only [Option.bind_eq_bind] at e
  obtain ⟨b1, h1, e⟩ := Option.bind_eq_some_iff.1 e
  have eb1 : b1 = true := (hs.leq rlo hy h1).2 y1
  subst eb1
  simp only [Bool.not_true, Bool.false_eq_true, if_false] at e
  obtain ⟨b2, h2, e⟩ := Option.bind_eq_some_iff.1 e
  have eb2 : b2 = true := (hs.leq hy rhi h2).2 y2
  subst eb2
  simp only [Bool.not_true, Bool.false_eq_true, if_false] at e
  obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨l, hl, e⟩ := Option.bind_eq_some_iff.1 e
  have rv := hs.add (base_sim hs hg hq hy G hv) (vline_sim hs hg hq ht hy hl)
  unfold Sq.G
  cases two
  · simp only [Bool.false_eq_true, if_false] at e ⊢
    rw [add_zero]
    exact (hs.le0 rv e).1 rfl
  · simp only [if_true] at e ⊢
    obtain ⟨r, hr, e⟩ := Option.bind_eq_some_iff.1 e
    have rt : R (o.add t (Side.nat o 1)) (x + 1) := hs.add ht hs.one
    have := (hs.le0 (hs.add rv (vline_sim hs hg hq rt hy hr)) e).1 rfl
    rwa [← add_assoc]

/-! ### The break lines -/

omit hg

theorem one_sim {mid : α} {x : ℝ} (hm : R mid x) (isHi : Bool) {sh : α} {d : ℝ} (hd : R sh d)
    {fs} (e : one o q mid isHi sh = some fs) :
    ∀ f ∈ levels.map (fun L => if isHi then (L - (h.chordAt x d).uA, -(h.chordAt x d).uB)
        else (L - (h.chordAt x d).lA, -(h.chordAt x d).lB)),
      ∃ f' ∈ fs, R f'.1 f.1 ∧ R f'.2 f.2 := by
  have rm := hs.add hm hd
  have lv : List.Forall₂ R ((List.range 6).map fun (i : Nat) => o.ofFrac i 4) levels := by
    have e : levels = (List.range 6).map fun i : ℕ => (i : ℝ) / 4 := by
      simp only [levels, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil]
      norm_num
    rw [e]
    refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun i _ => ?_))
    exact hs.frac i 4 (by norm_num)
  have fin : ∀ {be v : α} {bu w : ℝ}, R be bu → R v w →
      fs = ((List.range 6).map fun (i : Nat) => o.ofFrac i 4).map
        (fun L => (o.sub L (o.sub v (o.mul be mid)), Side.neg o be)) →
      ∀ f ∈ levels.map (fun L => (L - (w - bu * x), -bu)), ∃ f' ∈ fs, R f'.1 f.1 ∧ R f'.2 f.2 := by
    rintro be v bu w rb rv rfl f hf
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hf
    have := forall₂_pick lv hL
    obtain ⟨a, ha, ra⟩ := this
    exact ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, hs.sub ra (hs.sub rv (hs.mul rb hm)), hs.neg rb⟩
  cases isHi
  · simp only [one, Bool.false_eq_true, if_false, Option.pure_def, Option.bind_eq_bind] at e ⊢
    obtain ⟨be, hbe, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 e
    simp only [Option.some.injEq] at e
    have rb : R be (if x + d ≤ 0 then -(h.c / h.s) else h.s / h.c) := by
      rcases hs.ite_leq rm hs.zero hbe with ⟨c, k⟩ | ⟨c, k⟩ <;> cases k
      · rw [if_pos c]; exact hq.slL
      · rw [if_neg c]; exact hq.slR
    exact fin rb (lo_sim hs hq rm hv) e.symm
  · simp only [one, if_true, Option.pure_def, Option.bind_eq_bind] at e ⊢
    obtain ⟨be, hbe, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 e
    simp only [Option.some.injEq] at e
    have rb : R be (if x + d ≤ h.tp then h.s / h.c else -(h.c / h.s)) := by
      rcases hs.ite_leq rm hq.tp hbe with ⟨c, k⟩ | ⟨c, k⟩ <;> cases k
      · rw [if_pos c]; exact hq.slR
      · rw [if_neg c]; exact hq.slL
    exact fin rb (hi_sim hs hq rm hv) e.symm

theorem sloped_sim {mid : α} {x : ℝ} (hm : R mid x) (two : Bool) {fs}
    (e : sloped o q mid two = some fs) :
    ∀ f ∈ linesOf (h.chords two x), ∃ f' ∈ fs, R f'.1 f.1 ∧ R f'.2 f.2 := by
  simp only [sloped, Option.bind_eq_bind] at e
  obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨c, hc, e⟩ := Option.bind_eq_some_iff.1 e
  have A := one_sim hs hq hm false hs.zero ha
  have C := one_sim hs hq hm true hs.zero hc
  simp only [Bool.false_eq_true, if_false] at A
  simp only [if_true] at C
  intro f hf
  obtain ⟨E, hE, hf⟩ := List.mem_flatMap.1 hf
  cases two
  · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at e
    subst e
    simp only [Sq.chords, Bool.false_eq_true, if_false, List.mem_singleton] at hE
    subst hE
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨f', m, r⟩ := C f hf
      exact ⟨f', List.mem_append_right _ m, r⟩
    · obtain ⟨f', m, r⟩ := A f hf
      exact ⟨f', List.mem_append_left _ m, r⟩
  · simp only [if_true] at e
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨d, hd, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    have B := one_sim hs hq hm false hs.one hb
    have D := one_sim hs hq hm true hs.one hd
    simp only [Bool.false_eq_true, if_false] at B
    simp only [if_true] at D
    simp only [Sq.chords, if_true, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl <;> rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨f', m, r⟩ := C f hf
      exact ⟨f', List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ m)), r⟩
    · obtain ⟨f', m, r⟩ := A f hf
      exact ⟨f', List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)), r⟩
    · obtain ⟨f', m, r⟩ := D f hf
      exact ⟨f', List.mem_append_right _ m, r⟩
    · obtain ⟨f', m, r⟩ := B f hf
      exact ⟨f', List.mem_append_left _ (List.mem_append_right _ m), r⟩

omit hs hg hq in
theorem filterO_mem {β : Type} {p : β → Option Bool} {l r : List β} (e : filterO p l = some r)
    {a : β} (ha : a ∈ l) (hp : ∀ b, p a = some b → b = true) : a ∈ r := by
  induction l generalizing r with
  | nil => cases ha
  | cons x l ih =>
    simp only [filterO, Option.bind_eq_bind] at e
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨r', hr, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [hp b hb]; exact List.mem_cons_self
    · have := ih hr ha
      cases b
      · exact this
      · exact List.mem_cons_of_mem _ this

theorem hor_sim {hor : List α}
    (e : horList o q (o.ofFrac 5 4) (Side.neg o q.T) = some hor) :
    ∀ y ∈ h.hor, ∃ a ∈ hor, R a y := by
  have rlo := hs.neg hq.T
  have rhi : R (o.ofFrac 5 4) (5 / 4) := by simpa using hs.ofFrac 5 4 (by norm_num)
  have H : R (o.ofFrac 3 2) (3 / 2) := by simpa using hs.ofFrac 3 2 two_ne_zero
  have ap : ∀ {l1 l2 : List α} {l1' l2' : List ℝ}, List.Forall₂ R l1 l1' → List.Forall₂ R l2 l2' →
      List.Forall₂ R (l1 ++ l2) (l1' ++ l2') := fun a b => List.rel_append a b
  have one : ∀ (p : Nat) (h0 : ℝ), R (o.ofFrac p 4) h0 →
      List.Forall₂ R ([Side.nat o 0, q.as_, q.ac, q.T].map fun e => o.sub (o.ofFrac p 4) e)
        [h0 - 0, h0 - h.s * h.a, h0 - h.c * h.a, h0 - h.T] := fun p h0 r =>
    .cons (hs.sub r hs.zero) (.cons (hs.sub r hq.as_) (.cons (hs.sub r hq.ac)
      (.cons (hs.sub r hq.T) .nil)))
  have k0 : R (o.ofFrac 0 4) 0 := by simpa using hs.ofFrac 0 4 (by norm_num)
  have k3 : R (o.ofFrac 3 4) (3 / 4) := by simpa using hs.ofFrac 3 4 (by norm_num)
  have k4 : R (o.ofFrac 4 4) 1 := by
    have := hs.ofFrac 4 4 (by norm_num)
    norm_num at this ⊢; exact this
  have k5 : R (o.ofFrac 5 4) (5 / 4) := rhi
  have F : List.Forall₂ R
      ((layW.flatMap fun p => [Side.nat o 0, q.as_, q.ac, q.T].map fun e => o.sub (o.ofFrac p.1 4) e)
        ++ ([q.ss, q.scn, q.Ts].map fun e => o.sub (o.sub (o.ofFrac 3 2) q.off) e)
        ++ (q.tb.map fun z => o.sub (o.sub (o.ofFrac 3 2) q.off) z)
        ++ [Side.neg o q.T, o.ofFrac 5 4])
      h.horFull := by
    unfold Sq.horFull
    refine ap (ap (ap ?_ ?_) ?_) (.cons rlo (.cons rhi .nil))
    · simp only [layW, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact ap (one 0 0 k0) (ap (one 3 (3 / 4) k3) (ap (one 4 1 k4) (one 5 (5 / 4) k5)))
    · exact .cons (hs.sub (hs.sub H hq.off) hq.ss) (.cons (hs.sub (hs.sub H hq.off) hq.scn)
        (.cons (hs.sub (hs.sub H hq.off) hq.Ts) .nil))
    · have : ∀ {l : List α} {l' : List ℝ}, List.Forall₂ R l l' →
          List.Forall₂ R (l.map fun z => o.sub (o.sub (o.ofFrac 3 2) q.off) z)
            (l'.map fun z => 3 / 2 - h.off - z) := by
        intro l l' hl
        induction hl with
        | nil => exact .nil
        | cons r _ ih => exact .cons (hs.sub (hs.sub H hq.off) r) ih
      exact this hq.tb
  intro y hy
  obtain ⟨hy, c⟩ := List.mem_filter.1 hy
  obtain ⟨c1, c2⟩ := of_decide_eq_true c
  obtain ⟨a, ha, ra⟩ := forall₂_pick F hy
  refine ⟨a, ?_, ra⟩
  unfold horList at e
  refine filterO_mem e ha fun b hb => ?_
  simp only [Option.bind_eq_bind] at hb
  obtain ⟨b1, h1, hb⟩ := Option.bind_eq_some_iff.1 hb
  have eb1 : b1 = true := (hs.leq rlo ra h1).2 c1
  subst eb1
  simp only [if_true] at hb
  exact (hs.leq ra rhi hb).2 c2

/-! ### The strips -/

omit hs hg hq in
theorem allM_mem {β : Type} {f : β → Option Bool} {l : List β} (e : allM f l = true) {a : β}
    (ha : a ∈ l) : f a = some true := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [allM, Bool.and_eq_true] at e
    rcases List.mem_cons.1 ha with rfl | ha
    · exact eq_of_beq e.1
    · exact ih e.2 ha

include hg

theorem strip_sim (G : h.Good) {hor : List α} (hor_ok : ∀ y ∈ h.hor, ∃ a ∈ hor, R a y)
    {ta tb : α} {xa xb : ℝ} (ra : R ta xa) (rb : R tb xb) (hab : xa < xb) {two : Bool}
    (e : strip o g q hor (Side.neg o q.T) (o.ofFrac 5 4) ta tb two = true) :
    h.StripOK two xa xb := by
  have rmid : R (o.mul (o.add ta tb) (o.ofFrac 1 2)) ((xa + xb) * (1 / 2)) := by
    have := hs.mul (hs.add ra rb) (hs.ofFrac 1 2 two_ne_zero)
    simpa using this
  unfold strip at e
  have ne : leq o tb ta ≠ some true := fun c =>
    absurd ((hs.leq rb ra c).1 rfl) (not_le.2 hab)
  split at e
  · rename_i c; exact absurd c ne
  · exact absurd e Bool.false_ne_true
  dsimp only at e
  split at e
  · exact absurd e Bool.false_ne_true
  rename_i fs hfs
  have F := sloped_sim hs hq rmid two hfs
  rw [Bool.and_eq_true, Bool.and_eq_true] at e
  obtain ⟨⟨A, B⟩, C⟩ := e
  have T : ∀ t, t = xa ∨ t = xb → ∃ a, a ∈ [ta, tb] ∧ R a t := by
    rintro t (rfl | rfl)
    · exact ⟨ta, by simp, ra⟩
    · exact ⟨tb, by simp, rb⟩
  have horR : ∀ y ∈ h.hor, -h.T ≤ y ∧ y ≤ 5 / 4 := fun y hy =>
    of_decide_eq_true (List.mem_filter.1 hy).2
  have inside : ∀ (t : α) (x : ℝ), R t x → xa < x → x < xb →
      (do if (← lth o ta t) then lth o t tb else some false : Option Bool) = some true ∨
      (do if (← lth o ta t) then lth o t tb else some false : Option Bool) = none := by
    intro t x rt a b
    cases e1 : (do if (← lth o ta t) then lth o t tb else some false : Option Bool) with
    | none => exact Or.inr rfl
    | some w =>
      refine Or.inl (congrArg some ?_)
      simp only [Option.bind_eq_bind] at e1
      obtain ⟨b1, h1, e1⟩ := Option.bind_eq_some_iff.1 e1
      have eb1 : b1 = true := (hs.lth ra rt h1).2 a
      subst eb1
      simp only [if_true] at e1
      exact (hs.lth rt rb e1).2 b
  have both : ∀ t, t = xa ∨ t = xb → ∃ a, R a t ∧
      allM (fun y => vert o g q (Side.neg o q.T) (o.ofFrac 5 4) a y two) hor = true ∧
      allM (fun f => vert o g q (Side.neg o q.T) (o.ofFrac 5 4) a (o.add f.1 (o.mul f.2 a)) two)
        fs = true := by
    intro t ht
    obtain ⟨a, ha, rt⟩ := T t ht
    have := Option.some.inj (allM_mem A ha)
    rw [Bool.and_eq_true] at this
    exact ⟨a, rt, this⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht y hy
    obtain ⟨a, rt, h1, _⟩ := both t ht
    obtain ⟨b, hb, ry⟩ := hor_ok y hy
    exact vert_sim hs hg hq G rt ry (horR y hy).1 (horR y hy).2 (allM_mem h1 hb)
  · intro t ht f hf y1 y2
    obtain ⟨a, rt, _, h2⟩ := both t ht
    obtain ⟨f', hf', r1, r2⟩ := F f hf
    exact vert_sim hs hg hq G rt (hs.add r1 (hs.mul r2 rt)) y1 y2 (allM_mem h2 hf')
  · intro f hf y hy a b
    obtain ⟨f', hf', r1, r2⟩ := F f hf
    obtain ⟨y', hy', ry⟩ := hor_ok y hy
    have f0 : f.2 ≠ 0 := G.slopes_ne _ _ f hf
    have rt := hs.div (hs.sub ry r1) r2 f0
    have h1 := Option.some.inj (allM_mem B hf')
    have h2 := allM_mem h1 hy'
    simp only [Option.bind_eq_bind] at h2
    obtain ⟨w, hw, h2⟩ := Option.bind_eq_some_iff.1 h2
    have ew : w = true := by
      rcases inside _ _ rt a b with c | c
      · exact Option.some.inj (hw.symm.trans c)
      · exact absurd (hw.symm.trans c) (Option.some_ne_none w)
    subst ew
    simp only [if_true] at h2
    exact vert_sim hs hg hq G rt ry (horR y hy).1 (horR y hy).2 h2
  · intro f hf f1 hf1 ne' t et a b y1 y2
    obtain ⟨f', hf', r1, r2⟩ := F f hf
    obtain ⟨f1', hf1', s1, s2⟩ := F f1 hf1
    have key : ∀ (f g' : α × α) (x y : ℝ × ℝ), R f.1 x.1 → R f.2 x.2 → R g'.1 y.1 → R g'.2 y.2 →
        x.2 ≠ y.2 → ∀ t, t = (y.1 - x.1) / (x.2 - y.2) → xa < t → t < xb →
        -h.T ≤ x.1 + x.2 * t → x.1 + x.2 * t ≤ 5 / 4 →
        (do
          let d := o.sub f.2 g'.2
          if (← o.le0 d) && (← o.le0 (Side.neg o d)) then some true
          else
            let t := o.div (o.sub g'.1 f.1) d
            if (← (do if (← lth o ta t) then lth o t tb else some false : Option Bool)) then
              vert o g q (Side.neg o q.T) (o.ofFrac 5 4) t (o.add f.1 (o.mul f.2 t)) two
            else some true : Option Bool) = some true → h.G two t (x.1 + x.2 * t) ≤ 0 := by
      intro f g' x y r1 r2 s1 s2 ne t et a b y1 y2 e
      have rd := hs.sub r2 s2
      have d0 : x.2 - y.2 ≠ 0 := sub_ne_zero.2 ne
      have rt : R (o.div (o.sub g'.1 f.1) (o.sub f.2 g'.2)) t := by
        rw [et]; exact hs.div (hs.sub s1 r1) rd d0
      simp only [Option.bind_eq_bind] at e
      obtain ⟨b1, h1, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨b2, h2, e⟩ := Option.bind_eq_some_iff.1 e
      have nb : (b1 && b2) = false := by
        rw [Bool.and_eq_false_iff]
        rcases lt_or_gt_of_ne d0 with c | c
        · have := hs.le0 (hs.neg rd) h2
          refine Or.inr (Bool.eq_false_iff.2 fun k => ?_)
          have := this.1 k
          linarith
        · have := hs.le0 rd h1
          refine Or.inl (Bool.eq_false_iff.2 fun k => ?_)
          have := this.1 k
          linarith
      rw [nb] at e
      simp only [Bool.false_eq_true, if_false] at e
      obtain ⟨w, hw, e⟩ := Option.bind_eq_some_iff.1 e
      have ew : w = true := by
        rcases inside _ _ rt a b with c | c
        · exact Option.some.inj (hw.symm.trans c)
        · exact absurd (hw.symm.trans c) (Option.some_ne_none w)
      subst ew
      simp only [if_true] at e
      exact vert_sim hs hg hq G rt (hs.add r1 (hs.mul r2 rt)) y1 y2 e
    have P : ∀ {β : Type} {p : β → β → Option Bool} {l : List β}, pairsAll p l = true →
        ∀ a ∈ l, ∀ b ∈ l, a ≠ b → p a b = some true ∨ p b a = some true := by
      intro β p l
      induction l with
      | nil => intro _ a ha; cases ha
      | cons x l ih =>
        intro e a ha b hb ab
        rw [pairsAll, Bool.and_eq_true] at e
        rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
        · exact absurd (ha'.trans hb'.symm) ab
        · rw [ha']; exact Or.inl (allM_mem e.1 hb')
        · rw [hb']; exact Or.inr (allM_mem e.1 ha')
        · exact ih e.2 a ha' b hb' ab
    have ne'' : f' ≠ f1' := by
      rintro rfl
      exact ne' (hs.fn r2 s2)
    rcases P C f' hf' f1' hf1' ne'' with k | k
    · exact key f' f1' f f1 r1 r2 s1 s2 ne' t et a b y1 y2 k
    · have et' : t = (f.1 - f1.1) / (f1.2 - f.2) := by
        rw [et, ← neg_div_neg_eq, neg_sub, neg_sub]
      have same : f1.1 + f1.2 * t = f.1 + f.2 * t := by
        have d0 : f.2 - f1.2 ≠ 0 := sub_ne_zero.2 ne'
        have : t * (f.2 - f1.2) = f1.1 - f.1 := by rw [et, div_mul_cancel₀ _ d0]
        linarith
      rw [← same]
      exact key f1' f' f1 f s1 s2 r1 r2 ne'.symm t et' a b (same ▸ y1) (same ▸ y2) k

omit hq in
/-- **Soundness of the vertex check.** -/
theorem check_sim (G : h.Good) (e : check o g = true) (x : ℝ) (x1 : -(h.s * h.a) ≤ x)
    (x2 : x ≤ 1 - h.s * h.a) (y : ℝ) :
    h.lines (decide (x ≤ h.c * h.a - 1)) x y ≤ 10000 * h.area (3 / 2 - h.off - y) := by
  unfold check at e
  split at e
  · exact absurd e Bool.false_ne_true
  rename_i q' hq'
  have Q := geo_sim hs hg G.ntan G.c0.ne' G.s0.ne' hq'
  dsimp only at e
  split at e
  · exact absurd e Bool.false_ne_true
  rename_i hor hhor
  have H := hor_sim hs Q hhor
  rw [Bool.and_eq_true] at e
  have st := fun k (hk : k < 4) => List.all_eq_true.1 e.2 k (List.mem_range.2 hk)
  have m1 : R (Side.nat o 1) (1 : ℝ) := hs.one
  have c0' : R (Side.neg o q'.as_) (-(h.s * h.a)) := hs.neg Q.as_
  have c1' : R (o.sub q'.ac (Side.nat o 1)) (h.c * h.a - 1) := hs.sub Q.ac m1
  have c4' : R (o.sub (Side.nat o 1) q'.as_) (1 - h.s * h.a) := hs.sub m1 Q.as_
  have asac : -(h.s * h.a) < h.c * h.a - 1 := by
    have := G.csum
    have := mul_le_mul_of_nonneg_left G.a1 (add_pos G.c0 G.s0).le
    nlinarith
  refine G.lines_le ?_ (fun lt => ?_) (fun lt => ?_) (fun lt => ?_) x x1 x2 y
  · have k := st 0 (by norm_num)
    exact strip_sim hs hg Q G H c0' c1' asac k
  · have k := st 1 (by norm_num)
    exact strip_sim hs hg Q G H c1' hs.zero lt k
  · have k := st 2 (by norm_num)
    exact strip_sim hs hg Q G H hs.zero Q.tp lt k
  · have k := st 3 (by norm_num)
    exact strip_sim hs hg Q G H Q.tp c4' lt k

end

end SquareCover.Layer.Side
