import Hypergraph5.Basic
import Hypergraph5.GreedyProb
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Random greedy: truncation, degree reduction, finite facts, discharging duality, rejection bound
and tree recursion
-/

namespace Hypergraph.Greedy5

open Finset
open scoped Pointwise

variable (H : Hypergraph) (lam : ℕ → ℕ)

/-! ## 1. Greedy acceptance and its truncations -/

/-- greedy acceptance: `u` is accepted iff no edge through `u` has all its other vertices earlier
and accepted -/
def A (u : ℕ) : Prop :=
  ¬ ∃ e ∈ H.E, u ∈ e ∧ ∀ w ∈ e.erase u, ∃ _h : lam w < lam u, A w
termination_by lam u

/-- one step of the truncation -/
def T (B : ℕ → Prop) (u : ℕ) : Prop :=
  ¬ ∃ e ∈ H.E, u ∈ e ∧ ∀ w ∈ e.erase u, lam w < lam u ∧ B w

/-- the truncations `A₀ = true`, `A_{k+1} = T A_k` -/
def Ak : ℕ → ℕ → Prop
  | 0 => fun _ => True
  | k + 1 => T H lam (Ak k)

theorem T_antitone : Antitone (T H lam) := by
  intro B B' h u hu ⟨e, he, hue, hw⟩
  exact hu ⟨e, he, hue, fun w hw' => ⟨(hw w hw').1, h w (hw w hw').2⟩⟩

theorem A_fixed : A H lam = T H lam (A H lam) := by
  funext u
  refine propext ?_
  rw [A, T]
  simp only [exists_prop]

theorem Ak_sandwich (j : ℕ) : Ak H lam (2 * j + 1) ≤ A H lam ∧ A H lam ≤ Ak H lam (2 * j) := by
  have up : ∀ {B}, A H lam ≤ B → T H lam B ≤ A H lam := fun h =>
    (T_antitone H lam h).trans_eq (A_fixed H lam).symm
  have down : ∀ {B}, B ≤ A H lam → A H lam ≤ T H lam B := fun h =>
    (A_fixed H lam).le.trans (T_antitone H lam h)
  induction j with
  | zero =>
    have h0 : A H lam ≤ Ak H lam 0 := fun _ _ => trivial
    exact ⟨up h0, h0⟩
  | succ j ih =>
    have h2 : A H lam ≤ Ak H lam (2 * (j + 1)) := down ih.1
    exact ⟨up h2, h2⟩

theorem Ak_mono (j : ℕ) : Ak H lam (2 * j + 1) ≤ Ak H lam (2 * j + 3) ∧
    Ak H lam (2 * j + 2) ≤ Ak H lam (2 * j) := by
  induction j with
  | zero =>
    have h : Ak H lam 2 ≤ Ak H lam 0 := fun _ _ => trivial
    exact ⟨T_antitone H lam h, h⟩
  | succ j ih =>
    have h : Ak H lam (2 * (j + 1) + 2) ≤ Ak H lam (2 * (j + 1)) := T_antitone H lam ih.1
    exact ⟨T_antitone H lam h, h⟩

/-- vertices within distance `k` of `u` -/
def ball (u : ℕ) : ℕ → Finset ℕ
  | 0 => {u}
  | k + 1 => ball u k ∪ (H.E.filter fun e => ¬ Disjoint e (ball u k)).biUnion id

theorem ball_mono (u : ℕ) : Monotone (ball H u) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem mem_ball_succ {u k v w : ℕ} {e : Finset ℕ} (he : e ∈ H.E) (hv : v ∈ e)
    (hb : v ∈ ball H u k) (hw : w ∈ e) : w ∈ ball H u (k + 1) := by
  refine mem_union_right _ (mem_biUnion.2 ⟨e, mem_filter.2 ⟨he, ?_⟩, hw⟩)
  exact not_disjoint_iff.2 ⟨v, hv, hb⟩

/-- `A_k u` depends only on the labels within distance `k` of `u` and on the edges meeting
distance `≤ k - 1` -/
theorem Ak_local {H H' : Hypergraph} {lam lam' : ℕ → ℕ} {u k : ℕ}
    (hE : ∀ e : Finset ℕ, (∃ x ∈ e, x ∈ ball H u (k - 1)) → (e ∈ H.E ↔ e ∈ H'.E))
    (hlam : ∀ x ∈ ball H u k, lam x = lam' x) : Ak H lam k u ↔ Ak H' lam' k u := by
  have key : ∀ j ≤ k, ∀ v ∈ ball H u (k - j), (Ak H lam j v ↔ Ak H' lam' j v) := by
    intro j
    induction j with
    | zero => intro _ v _; exact Iff.rfl
    | succ j ih =>
      intro hj v hv
      have hv1 : v ∈ ball H u (k - 1) := ball_mono H u (by omega) hv
      have hvk : v ∈ ball H u k := ball_mono H u (by omega) hv
      have hedge : ∀ e : Finset ℕ, v ∈ e → (e ∈ H.E ↔ e ∈ H'.E) := fun e h => hE e ⟨v, h, hv1⟩
      have hw : ∀ e ∈ H.E, v ∈ e → ∀ w ∈ e.erase v,
          (lam w < lam v ∧ Ak H lam j w ↔ lam' w < lam' v ∧ Ak H' lam' j w) := by
        intro e he hve w hwe
        have hwb : w ∈ ball H u (k - j) := by
          have := mem_ball_succ H he hve hv (mem_of_mem_erase hwe)
          rwa [show k - (j + 1) + 1 = k - j by omega] at this
        rw [hlam w (ball_mono H u (by omega) hwb), hlam v hvk, ih (by omega) w hwb]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨e, he, hve, h⟩
        exact ⟨e, (hedge e hve).1 he, hve, fun w hwe => (hw e he hve w hwe).1 (h w hwe)⟩
      · rintro ⟨e, he, hve, h⟩
        have he' := (hedge e hve).2 he
        exact ⟨e, he', hve, fun w hwe => (hw e he' hve w hwe).2 (h w hwe)⟩
  exact key k le_rfl u (by simp [ball])

open Classical in
/-- the vertices not accepted form a transversal -/
theorem rejected_isTransversal (hinj : Set.InjOn lam H.V) :
    H.IsTransversal (H.V.filter fun u => ¬ A H lam u) := by
  refine ⟨filter_subset _ _, fun e he => ?_⟩
  by_contra hcon
  have hacc : ∀ x ∈ e, A H lam x := by
    intro x hx
    by_contra hx'
    exact hcon ⟨x, mem_inter.2 ⟨hx, mem_filter.2 ⟨H.subset e he hx, hx'⟩⟩⟩
  have hne : e.Nonempty := card_pos.1 (by rw [H.uniform e he]; omega)
  obtain ⟨x, hx, hmax⟩ := e.exists_max_image lam hne
  have hfix := hacc x hx
  rw [A] at hfix
  refine hfix ⟨e, he, hx, fun w hw => ?_⟩
  obtain ⟨hwx, hwe⟩ := mem_erase.1 hw
  refine ⟨lt_of_le_of_ne (hmax w hwe) fun h => hwx ?_, hacc w hwe⟩
  exact hinj (H.subset e he hwe) (H.subset e he hx) h

open Classical in
theorem τ_le_rejected (hinj : Set.InjOn lam H.V) :
    H.τ ≤ (H.V.filter fun u => ¬ A H lam u).card :=
  τ_le (rejected_isTransversal H lam hinj)

open Classical in
/-- every odd truncation gives an upper bound for `τ` -/
theorem τ_le_truncation (hinj : Set.InjOn lam H.V) (j : ℕ) :
    H.τ ≤ (H.V.filter fun u => ¬ Ak H lam (2 * j + 1) u).card := by
  refine (τ_le_rejected H lam hinj).trans (card_le_card fun u hu => ?_)
  rw [mem_filter] at hu ⊢
  exact ⟨hu.1, fun h => hu.2 ((Ak_sandwich H lam j).1 u h)⟩

/-! ## 2. Degree reduction -/

theorem mem_V_of_deg_pos {v : ℕ} (h : 0 < H.deg v) : v ∈ H.V := by
  obtain ⟨e, he⟩ := card_pos.1 h
  rw [mem_filter] at he
  exact H.subset e he.1 he.2

/-- deleting a vertex of degree at least 5 lowers `3(n + m)` by at least 18 -/
theorem degree_drop {v : ℕ} (h : 5 ≤ H.deg v) :
    H.τ ≤ (H.delV v).τ + 1 ∧
      3 * ((H.delV v).V.card + (H.delV v).E.card) + 18 ≤ 3 * (H.V.card + H.E.card) := by
  have hv : v ∈ H.V := mem_V_of_deg_pos H (by omega)
  refine ⟨τ_le_delV hv, ?_⟩
  have h1 : (H.delV v).V.card + 1 = H.V.card := card_erase_add_one hv
  have h2 : H.deg v + (H.delV v).E.card = H.E.card :=
    card_filter_add_card_filter_not (s := H.E) fun e => v ∈ e
  omega

/-- a counterexample to `16 τ ≤ 3 (n + m)` with the fewest vertices has maximum degree at most 4 -/
theorem deg_le_four_of_minimal
    (hmin : ∀ G : Hypergraph, G.V.card < H.V.card → 16 * G.τ ≤ 3 * (G.V.card + G.E.card))
    (hbad : ¬ 16 * H.τ ≤ 3 * (H.V.card + H.E.card)) : ∀ v, H.deg v ≤ 4 := by
  intro v
  by_contra h
  have h5 : 5 ≤ H.deg v := by omega
  obtain ⟨h1, h2⟩ := degree_drop H h5
  have h3 := hmin (H.delV v)
    (card_erase_lt_of_mem (mem_V_of_deg_pos H (by omega)))
  omega

/-! ## 3. The two tight blocks -/

def blockF : List (Finset ℕ) :=
  [{2,3,4,6,9}, {0,1,2,4,7}, {1,3,6,7,8}, {0,4,5,6,8}, {2,5,7,8,9}, {0,1,3,5,9}]

def blockF' : List (Finset ℕ) :=
  [{0,1,2,3,4}, {0,1,2,5,6}, {0,1,7,8,9}, {2,3,7,8,9}, {3,4,5,6,7}, {4,5,6,8,9}]

/-- `S` contains no edge of `F` -/
def Free (F : List (Finset ℕ)) (S : Finset ℕ) : Prop := ∀ e ∈ F, ¬ e ⊆ S

instance (F : List (Finset ℕ)) : DecidablePred (Free F) := fun S => by
  unfold Free; infer_instance

theorem blockF_maximal_free : ∀ S ∈ (range 10).powerset,
    Free blockF S → (∀ v ∈ range 10, v ∉ S → ¬ Free blockF (insert v S)) → S.card = 7 := by
  decide +kernel

theorem blockF'_maximal_free : ∀ S ∈ (range 10).powerset,
    Free blockF' S → (∀ v ∈ range 10, v ∉ S → ¬ Free blockF' (insert v S)) → S.card = 7 := by
  decide +kernel

/-! ## 4. Discharging duality -/

section Duality

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (inc : E → Finset V) (s : V → ℝ)

/-- the edges through `u` -/
def star (u : V) : Finset E := univ.filter fun e => u ∈ inc e

/-- a discharging: nonnegative weights on incidences, total 1 at each vertex, every edge
balance nonnegative -/
structure Discharging (w : V → E → ℝ) : Prop where
  nonneg : ∀ u e, 0 ≤ w u e
  supp : ∀ u e, u ∉ inc e → w u e = 0
  total : ∀ u, ∑ e, w u e = 1
  balance : ∀ e, 0 ≤ ∑ u, w u e * s u

/-- the Hall condition -/
def Hall : Prop := ∀ D : Finset E,
  ∑ u ∈ univ.filter (fun u => s u < 0 ∧ star inc u ⊆ D), -s u ≤
    ∑ u ∈ univ.filter (fun u => 0 < s u ∧ (star inc u ∩ D).Nonempty), s u

theorem hall_of_discharging {w : V → E → ℝ} (h : Discharging inc s w) : Hall inc s := by
  intro D
  set α : V → ℝ := fun u => ∑ e ∈ D, w u e with hα
  have h0 : ∀ u, 0 ≤ α u := fun u => sum_nonneg fun e _ => h.nonneg u e
  have h1 : ∀ u, α u ≤ 1 := fun u => h.total u ▸
    sum_le_sum_of_subset_of_nonneg (subset_univ D) fun e _ _ => h.nonneg u e
  have zero : ∀ u, ¬ (star inc u ∩ D).Nonempty → α u = 0 := by
    intro u hu
    refine sum_eq_zero fun e he => h.supp u e fun hue => hu ⟨e, ?_⟩
    exact mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, hue⟩, he⟩
  have one : ∀ u, star inc u ⊆ D → α u = 1 := by
    intro u hu
    rw [← h.total u]
    refine sum_subset (subset_univ D) fun e _ he => h.supp u e fun hue => he (hu ?_)
    exact mem_filter.2 ⟨mem_univ _, hue⟩
  have hbal : 0 ≤ ∑ u, α u * s u := by
    have : ∑ u, α u * s u = ∑ e ∈ D, ∑ u, w u e * s u := by
      simp only [hα, sum_mul]; exact sum_comm
    rw [this]; exact sum_nonneg fun e _ => h.balance e
  rw [sum_filter, sum_filter]
  have key : ∀ u, α u * s u ≤
      (if 0 < s u ∧ (star inc u ∩ D).Nonempty then s u else 0) -
        (if s u < 0 ∧ star inc u ⊆ D then -s u else 0) := by
    intro u
    rcases lt_trichotomy (s u) 0 with hs | hs | hs
    · rw [ite_eq_right (fun h => absurd h.1 (not_lt.2 hs.le))]
      by_cases hD : star inc u ⊆ D
      · rw [ite_eq_left ⟨hs, hD⟩, one u hD]; linarith
      · rw [ite_eq_right (fun h => hD h.2)]
        have := mul_nonpos_of_nonneg_of_nonpos (h0 u) hs.le
        linarith
    · simp [hs]
    · rw [ite_eq_right (fun h => absurd h.1 (not_lt.2 hs.le)) (c := s u < 0 ∧ _)]
      by_cases hD : (star inc u ∩ D).Nonempty
      · rw [ite_eq_left ⟨hs, hD⟩]
        have := mul_le_of_le_one_left hs.le (h1 u)
        linarith
      · rw [ite_eq_right (fun h => hD h.2), zero u hD]; simp
  have := hbal.trans (sum_le_sum fun u _ => key u)
  rw [sum_sub_distrib] at this
  linarith

variable (hcov : ∀ u, (star inc u).Nonempty)

/-- the layer-cake step: the Hall condition gives the inequality for every nonnegative `y` -/
theorem layer_cake (hall : Hall inc s) (y : E → ℝ) (hy : ∀ e, 0 ≤ y e) :
    0 ≤ ∑ u, s u * (if 0 < s u then (star inc u).sup' (hcov u) y
      else (star inc u).inf' (hcov u) y) := by
  induction hn : (univ.filter fun e => 0 < y e).card using Nat.strong_induction_on
    generalizing y with
  | _ n ih =>
    set D := univ.filter fun e => 0 < y e with hD
    have zero : ∀ e, e ∉ D → y e = 0 := fun e he =>
      le_antisymm (not_lt.1 fun h => he (mem_filter.2 ⟨mem_univ _, h⟩)) (hy e)
    rcases D.eq_empty_or_nonempty with h | h
    · have : y = 0 := funext fun e => zero e (by simp [h])
      subst this
      refine le_of_eq (sum_eq_zero fun u _ => ?_).symm
      split_ifs
      · rw [show (star inc u).sup' (hcov u) (0 : E → ℝ) = 0 from sup'_const _ _, mul_zero]
      · rw [show (star inc u).inf' (hcov u) (0 : E → ℝ) = 0 from inf'_const _ _, mul_zero]
    obtain ⟨e0, he0, hmin⟩ := D.exists_min_image y h
    set t := y e0 with ht
    have htpos : 0 < t := (mem_filter.1 he0).2
    set y' : E → ℝ := fun e => if e ∈ D then y e - t else 0 with hy'
    have hy'0 : ∀ e, 0 ≤ y' e := by
      intro e
      simp only [hy']
      split_ifs with he
      · exact sub_nonneg.2 (hmin e he)
      · exact le_rfl
    have hsplit : ∀ e, y e = y' e + (if e ∈ D then t else 0) := by
      intro e
      simp only [hy']
      split_ifs with he
      · ring
      · rw [zero e he, add_zero]
    have hlt : (univ.filter fun e => 0 < y' e).card < n := by
      rw [← hn]
      refine card_lt_card ⟨fun e he => ?_, fun hsub => ?_⟩
      · by_contra hc
        simp [hy', hc] at he
      · have := (mem_filter.1 (hsub he0)).2
        simp [hy', he0, ← ht] at this
    have hsup : ∀ u, (star inc u).sup' (hcov u) y =
        (star inc u).sup' (hcov u) y' + (if (star inc u ∩ D).Nonempty then t else 0) := by
      intro u
      split_ifs with hm
      · obtain ⟨e1, he1⟩ := hm
        obtain ⟨he1s, he1D⟩ := mem_inter.1 he1
        have h1 : t ≤ (star inc u).sup' (hcov u) y := (hmin e1 he1D).trans (le_sup' y he1s)
        apply le_antisymm
        · refine sup'_le _ _ fun e he => ?_
          rw [hsplit e]
          refine add_le_add (le_sup' y' he) ?_
          split_ifs
          · exact le_rfl
          · exact htpos.le
        · have : (star inc u).sup' (hcov u) y' ≤ (star inc u).sup' (hcov u) y - t := by
            refine sup'_le _ _ fun e he => ?_
            simp only [hy']
            split_ifs
            · exact sub_le_sub_right (le_sup' y he) t
            · exact sub_nonneg.2 h1
          linarith
      · rw [add_zero]
        refine sup'_congr _ rfl fun e he => ?_
        have : e ∉ D := fun heD => hm ⟨e, mem_inter.2 ⟨he, heD⟩⟩
        rw [hsplit e, ite_eq_right this, add_zero]
    have hinf : ∀ u, (star inc u).inf' (hcov u) y =
        (star inc u).inf' (hcov u) y' + (if star inc u ⊆ D then t else 0) := by
      intro u
      split_ifs with hm
      · apply le_antisymm
        · have : (star inc u).inf' (hcov u) y - t ≤ (star inc u).inf' (hcov u) y' := by
            refine le_inf' _ _ fun e he => ?_
            simp only [hy', ite_eq_left (hm he)]
            exact sub_le_sub_right (inf'_le y he) t
          linarith
        · refine le_inf' _ _ fun e he => ?_
          rw [hsplit e, ite_eq_left (hm he)]
          exact add_le_add (inf'_le y' he) le_rfl
      · obtain ⟨e1, he1, he1D⟩ := not_subset.1 hm
        have a : (star inc u).inf' (hcov u) y = 0 :=
          le_antisymm ((inf'_le y he1).trans_eq (zero e1 he1D))
            (le_inf' _ _ fun e _ => hy e)
        have b : (star inc u).inf' (hcov u) y' = 0 :=
          le_antisymm ((inf'_le y' he1).trans_eq (by simp [hy', he1D]))
            (le_inf' _ _ fun e _ => hy'0 e)
        rw [a, b, add_zero]
    have hrec := ih _ hlt y' hy'0 rfl
    have hD' := hall D
    have expand : ∑ u, s u * (if 0 < s u then (star inc u).sup' (hcov u) y
          else (star inc u).inf' (hcov u) y) =
        (∑ u, s u * (if 0 < s u then (star inc u).sup' (hcov u) y'
          else (star inc u).inf' (hcov u) y')) +
        t * ((∑ u ∈ univ.filter (fun u => 0 < s u ∧ (star inc u ∩ D).Nonempty), s u) -
          ∑ u ∈ univ.filter (fun u => s u < 0 ∧ star inc u ⊆ D), -s u) := by
      rw [sum_filter, sum_filter, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rcases lt_trichotomy (s u) 0 with hs | hs | hs
      · have hn0 : ¬ 0 < s u := not_lt.2 hs.le
        rw [ite_eq_right hn0, ite_eq_right hn0, hinf u, ite_eq_right (show ¬ (0 < s u ∧ (star inc u ∩ D).Nonempty) from fun h => hn0 h.1)]
        by_cases hm : star inc u ⊆ D
        · rw [ite_eq_left hm, ite_eq_left ⟨hs, hm⟩]; ring
        · rw [ite_eq_right hm, ite_eq_right (fun h => hm h.2)]; ring
      · simp [hs]
      · have hn0 : ¬ s u < 0 := not_lt.2 hs.le
        rw [ite_eq_left hs, ite_eq_left hs, hsup u, ite_eq_right (show ¬ (s u < 0 ∧ star inc u ⊆ D) from fun h => hn0 h.1)]
        by_cases hm : (star inc u ∩ D).Nonempty
        · rw [ite_eq_left hm, ite_eq_left ⟨hs, hm⟩]; ring
        · rw [ite_eq_right hm, ite_eq_right (fun h => hm h.2)]; ring
    rw [expand]
    exact add_nonneg hrec (mul_nonneg htpos.le (sub_nonneg.2 hD'))

include hcov in
theorem discharging_of_hall (hall : Hall inc s) : ∃ w, Discharging inc s w := by
  classical
  set W : Set (V → E → ℝ) :=
    {w | (∀ u e, 0 ≤ w u e) ∧ (∀ u e, u ∉ inc e → w u e = 0) ∧ ∀ u, ∑ e, w u e = 1} with hW
  set b : (V → E → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun w e => ∑ u, w u e * s u
      map_add' := fun x y => by
        funext e; simp [add_mul, sum_add_distrib]
      map_smul' := fun c x => by
        funext e; simp [mul_sum, mul_assoc] } with hb
  have hbc : Continuous b := by
    refine continuous_pi fun e => ?_
    show Continuous fun w : V → E → ℝ => ∑ u, w u e * s u
    fun_prop
  have vertex : ∀ c : V → E, (∀ u, c u ∈ star inc u) →
      (fun u => Pi.single (c u) (1 : ℝ)) ∈ W := by
    intro c hc
    refine ⟨fun u e => ?_, fun u e h => ?_, fun u => ?_⟩
    · by_cases he : e = c u
      · subst he; simp
      · simp [he]
    · have : e ≠ c u := fun he => h (he ▸ (mem_filter.1 (hc u)).2)
      simp [this]
    · simp
  have hWconv : Convex ℝ W := by
    rintro x ⟨x0, xs, xt⟩ y ⟨y0, ys, yt⟩ p q hp hq hpq
    refine ⟨fun u e => ?_, fun u e h => ?_, fun u => ?_⟩
    · exact add_nonneg (mul_nonneg hp (x0 u e)) (mul_nonneg hq (y0 u e))
    · simp [xs u e h, ys u e h]
    · simp [sum_add_distrib, ← mul_sum, xt u, yt u, hpq]
  have hWcl : IsClosed W := by
    simp only [hW, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun u => isClosed_iInter fun e =>
        isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun u => isClosed_iInter fun e => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun u => isClosed_eq (by fun_prop) continuous_const
  have hWc : IsCompact W := by
    have : IsCompact (Set.univ.pi fun _ : V => Set.univ.pi fun _ : E => Set.Icc (0:ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    refine this.of_isClosed_subset hWcl fun w hw u _ e _ => ⟨hw.1 u e, ?_⟩
    exact hw.2.2 u ▸ single_le_sum (fun e _ => hw.1 u e) (mem_univ e)
  set C : Set (E → ℝ) := Set.Iic (0 : E → ℝ) + b '' W with hC
  have hCconv : Convex ℝ C := (convex_Iic (0 : E → ℝ)).add (hWconv.linear_image b)
  have hCcl : IsClosed C := isClosed_Iic.add_right_of_isCompact (hWc.image hbc)
  by_cases h0 : (0 : E → ℝ) ∈ C
  · obtain ⟨n, hn, _, ⟨w, hw, rfl⟩, h⟩ := Set.mem_add.1 h0
    refine ⟨w, hw.1, hw.2.1, hw.2.2, fun e => ?_⟩
    have h1 := congrFun h e
    have h2 : n e ≤ 0 := hn e
    change n e + ∑ u, w u e * s u = 0 at h1
    linarith
  exfalso
  obtain ⟨f, c, hf, hc⟩ := geometric_hahn_banach_closed_point hCconv hCcl h0
  rw [map_zero] at hc
  set y : E → ℝ := fun e => f (Pi.single e 1) with hydef
  have frep : ∀ x : E → ℝ, f x = ∑ e, x e * y e := by
    intro x
    conv_lhs => rw [← univ_sum_single x]
    rw [map_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [hydef, show Pi.single e (x e) = x e • Pi.single (M := fun _ => ℝ) e 1 by
      rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul]
  choose c0 hc0 using hcov
  have memC : ∀ w ∈ W, ∀ n : E → ℝ, n ≤ 0 → n + b w ∈ C := fun w hw n hn =>
    Set.add_mem_add hn ⟨w, hw, rfl⟩
  have hy : ∀ e, 0 ≤ y e := by
    intro e
    by_contra hneg
    push Not at hneg
    have hw := vertex c0 hc0
    set t : ℝ := |f (b fun u => Pi.single (c0 u) 1)| / (-y e) with ht
    have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) (by linarith)
    have hn : Pi.single e (-t) ≤ (0 : E → ℝ) := by
      intro x
      by_cases hx : x = e
      · subst hx; simpa using ht0
      · simp [hx]
    have h1 := hf _ (memC _ hw _ hn)
    have h2 : f (Pi.single e (-t)) = -t * y e := by
      rw [frep, sum_eq_single e (fun x _ hx => by simp [hx]) (by simp)]
      simp
    have h3 : -t * y e = |f (b fun u => Pi.single (c0 u) 1)| := by
      have : y e ≠ 0 := hneg.ne
      rw [ht]; field_simp
    rw [map_add, h2, h3] at h1
    have := neg_abs_le (f (b fun u => Pi.single (c0 u) 1))
    linarith
  have hcov' : ∀ u, (star inc u).Nonempty := fun u => ⟨c0 u, hc0 u⟩
  have pick : ∀ u, ∃ e ∈ star inc u, y e =
      if 0 < s u then (star inc u).sup' (hcov' u) y else (star inc u).inf' (hcov' u) y := by
    intro u
    split_ifs
    · obtain ⟨e, he, h⟩ := exists_mem_eq_sup' (hcov' u) y
      exact ⟨e, he, h.symm⟩
    · obtain ⟨e, he, h⟩ := exists_mem_eq_inf' (hcov' u) y
      exact ⟨e, he, h.symm⟩
  choose c1 hc1 hval using pick
  have h1 := hf _ (memC _ (vertex c1 hc1) 0 le_rfl)
  rw [zero_add, frep] at h1
  have h2 : ∑ e, b (fun u => Pi.single (c1 u) 1) e * y e = ∑ u, s u * y (c1 u) := by
    change ∑ e, (∑ u, (Pi.single (c1 u) (1:ℝ) : E → ℝ) e * s u) * y e = _
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single (c1 u) (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have h3 := layer_cake inc s hcov' hall y hy
  simp only [← hval] at h3
  linarith

include hcov in
/-- discharging weights exist iff the Hall condition holds -/
theorem discharging_iff_hall : (∃ w, Discharging inc s w) ↔ Hall inc s :=
  ⟨fun ⟨_, h⟩ => hall_of_discharging inc s h, discharging_of_hall inc s hcov⟩

end Duality

/-! ## 5. The universal rejection bound -/

section Prob

open MeasureTheory Hypergraph.Greedy
open scoped ENNReal


/-- the label of a vertex, read from a labelling of `H.V` -/
def val (ω : H.V → ℝ) (u : ℕ) : ℝ := if h : u ∈ H.V then ω ⟨u, h⟩ else 0

/-- the ranks of the real labels, as a labelling into `ℕ` -/
noncomputable def rank (ω : H.V → ℝ) (u : ℕ) : ℕ :=
  (H.V.filter fun w => val H ω w < val H ω u).card

variable {H}

theorem val_of_mem (ω : H.V → ℝ) {u : ℕ} (h : u ∈ H.V) : val H ω u = ω ⟨u, h⟩ := dif_pos h

theorem rank_lt_iff (ω : H.V → ℝ) {w u : ℕ} (hw : w ∈ H.V) :
    rank H ω w < rank H ω u ↔ val H ω w < val H ω u := by
  constructor
  · intro h
    by_contra hc
    refine h.not_ge (card_le_card fun x hx => ?_)
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans_le (not_lt.1 hc)⟩
  · intro h
    refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · rw [mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans h⟩
    · have := (mem_filter.1 (hsub (mem_filter.2 ⟨hw, h⟩))).2
      exact lt_irrefl _ this

/-- a rejected vertex has an edge whose other vertices all have smaller labels -/
theorem exists_edge_below_of_rejected (ω : H.V → ℝ) {v : ℕ} (h : ¬ A H (rank H ω) v) :
    ∃ e ∈ H.E, v ∈ e ∧ ∀ w ∈ e.erase v, val H ω w < val H ω v := by
  rw [A, not_not] at h
  obtain ⟨e, he, hve, hw⟩ := h
  refine ⟨e, he, hve, fun w hwe => ?_⟩
  obtain ⟨hlt, -⟩ := hw w hwe
  exact (rank_lt_iff ω (H.subset e he (mem_of_mem_erase hwe))).1 hlt

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ν_Iio {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : ν.real (Set.Iio t) = t := by
  have e : Set.Iio t ∩ Set.Icc 0 1 = Set.Ico 0 t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, (h.2.trans_le ht.2).le⟩⟩
  rw [measureReal_def, ν, Measure.restrict_apply measurableSet_Iio, e, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal ht.1]

/-- the probability that the coordinate `i` is below `t` -/
theorem μ_coord_lt (i : ι) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (μ ι).real {ω | ω i < t} = t := by
  have h : μ ι (Function.eval i ⁻¹' Set.Iio t) = ν (Set.Iio t) :=
    (measurePreserving_eval (fun _ : ι => ν) i).measure_preimage
      measurableSet_Iio.nullMeasurableSet
  change (μ ι).real (Function.eval i ⁻¹' Set.Iio t) = t
  rw [measureReal_def, h, ← measureReal_def, ν_Iio ht]

/-- the probability that all coordinates of `a` are below `t` -/
theorem μ_all_lt (a : Finset ι) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (μ ι).real (⋂ i ∈ a, {ω | ω i < t}) = t ^ a.card := by
  rw [measureReal_def, indep_family (fun i => {ω : ι → ℝ | ω i < t}) (fun i => {i}) a
    (fun i _ ω ω' h => by simp [h i rfl])
    (fun i _ => measurableSet_lt (measurable_pi_apply i) measurable_const)
    (fun i _ j _ hij => by simpa using hij), ENNReal.toReal_prod]
  simp only [← measureReal_def, μ_coord_lt _ ht, prod_const]

/-- events "some coordinate of `a j` is at least `t`" are positively correlated -/
theorem μ_no_block {κ : Type} [DecidableEq κ] (a : κ → Finset ι) (s : Finset κ) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∏ j ∈ s, (1 - t ^ (a j).card) ≤ (μ ι).real {ω | ∀ j ∈ s, ∃ i ∈ a j, t ≤ ω i} := by
  have meas : ∀ (b : κ → Finset ι) (s : Finset κ),
      MeasurableSet {ω : ι → ℝ | ∀ j ∈ s, ∃ i ∈ b j, t ≤ ω i} := by
    intro b s
    have : {ω : ι → ℝ | ∀ j ∈ s, ∃ i ∈ b j, t ≤ ω i} = ⋂ j ∈ s, ⋃ i ∈ b j, {ω | t ≤ ω i} := by
      ext ω; simp
    rw [this]
    exact s.measurableSet_biInter fun j _ => (b j).measurableSet_biUnion fun i _ =>
      measurableSet_le measurable_const (measurable_pi_apply i)
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    set G := {ω : ι → ℝ | ∀ j ∈ s, ∃ i ∈ a j, t ≤ ω i} with hG
    set D := ⋂ i ∈ a k, {ω : ι → ℝ | ω i < t} with hD
    set G' := {ω : ι → ℝ | ∀ j ∈ s, ∃ i ∈ a j \ a k, t ≤ ω i} with hG'
    have mD : MeasurableSet D := (a k).measurableSet_biInter fun i _ =>
      measurableSet_lt (measurable_pi_apply i) measurable_const
    have e1 : {ω : ι → ℝ | ∀ j ∈ insert k s, ∃ i ∈ a j, t ≤ ω i} = G \ D := by
      ext ω
      simp only [hG, hD, Set.mem_setOf_eq, forall_mem_insert, Set.mem_diff, Set.mem_iInter,
        not_forall, not_lt, exists_prop]
      exact and_comm
    have e2 : G ∩ D = D ∩ G' := by
      ext ω
      simp only [hG, hD, hG', Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, fun j hj => ?_⟩
        obtain ⟨i, hi, hti⟩ := h1 j hj
        exact ⟨i, ⟨hi, fun hik => (h2 i hik).not_ge hti⟩, hti⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun j hj => ?_, h1⟩
        obtain ⟨i, hi, hti⟩ := h2 j hj
        exact ⟨i, hi.1, hti⟩
    have indep : (μ ι).real (D ∩ G') = (μ ι).real D * (μ ι).real G' := by
      have hDd : Dep D (a k : Set ι) := by
        intro ω ω' h
        simp only [hD, Set.mem_iInter, Set.mem_setOf_eq]
        exact forall₂_congr fun i hi => by rw [h i hi]
      have hGd : Dep G' (a k : Set ι)ᶜ := by
        intro ω ω' h
        refine forall₂_congr fun j _ => exists_congr fun i => and_congr_right fun hi => ?_
        rw [h i (by simpa using (mem_sdiff.1 hi).2)]
      rw [measureReal_def, indep_two hDd hGd mD (meas (fun j => a j \ a k) s),
        ENNReal.toReal_mul]
      rfl
    have hsub : G' ⊆ G := fun ω h j hj => by
      obtain ⟨i, hi, hti⟩ := h j hj
      exact ⟨i, (mem_sdiff.1 hi).1, hti⟩
    have h1 : (μ ι).real (G ∩ D) ≤ t ^ (a k).card * (μ ι).real G := by
      rw [e2, indep, hD, μ_all_lt _ ht]
      exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg ht.1 _)
    have h2 := measureReal_diff_add_inter (μ := μ ι) (s := G) mD
    have h3 : 0 ≤ 1 - t ^ (a k).card := sub_nonneg.2 (pow_le_one₀ ht.1 ht.2)
    rw [prod_insert hk, e1]
    have h4 := mul_le_mul_of_nonneg_left ih h3
    nlinarith

theorem integral_ν (f : ℝ → ℝ) : ∫ x, f x ∂ν = ∫ x in (0:ℝ)..1, f x := by
  rw [ν, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

variable (H)

/-- **universal rejection bound**: with i.i.d. uniform labels, a vertex of degree `d` is rejected
with probability at most `1 - ∫₀¹ (1 - t⁴)^d` -/
theorem rejection_bound {v : ℕ} (hv : v ∈ H.V) :
    (μ H.V).real {ω | ¬ A H (rank H ω) v} ≤ 1 - ∫ t in (0:ℝ)..1, (1 - t ^ 4) ^ H.deg v := by
  set x : H.V := ⟨v, hv⟩ with hx
  set s := H.E.filter fun e => v ∈ e with hs
  set a : Finset ℕ → Finset H.V := fun e => (e.erase v).subtype (· ∈ H.V) with ha
  set Good : Set (H.V → ℝ) := {ω | ∀ e ∈ s, ∃ i ∈ a e, ω x ≤ ω i} with hGood
  have mG : MeasurableSet Good := by
    have : Good = ⋂ e ∈ s, ⋃ i ∈ a e, {ω | ω x ≤ ω i} := by ext ω; simp [hGood]
    rw [this]
    exact s.measurableSet_biInter fun e _ => (a e).measurableSet_biUnion fun i _ =>
      measurableSet_le (measurable_pi_apply x) (measurable_pi_apply i)
  have hbad : {ω : H.V → ℝ | ¬ A H (rank H ω) v} ⊆ Goodᶜ := by
    intro ω h hg
    obtain ⟨e, he, hve, hw⟩ := exists_edge_below_of_rejected ω h
    obtain ⟨i, hi, hle⟩ := hg e (mem_filter.2 ⟨he, hve⟩)
    have hi' : (i : ℕ) ∈ e.erase v := mem_subtype.1 hi
    have := hw _ hi'
    rw [val_of_mem ω i.2, val_of_mem ω hv] at this
    exact this.not_ge hle
  have hcard : ∀ e ∈ s, (a e).card = 4 := by
    intro e he
    obtain ⟨heE, hve⟩ := mem_filter.1 he
    have : ∀ w ∈ e.erase v, w ∈ H.V := fun w hw => H.subset e heE (mem_of_mem_erase hw)
    rw [ha]
    simp only [card_subtype, filter_true_of_mem this, card_erase_of_mem hve, H.uniform e heE]
  have hcond : ∀ t ∈ Set.Icc (0:ℝ) 1, (1 - t ^ 4) ^ H.deg v ≤ Greedy.cond Good x t := by
    intro t ht
    have e1 : {ω : H.V → ℝ | Function.update ω x t ∈ Good} =
        {ω | ∀ e ∈ s, ∃ i ∈ a e, t ≤ ω i} := by
      ext ω
      refine forall₂_congr fun e _ => exists_congr fun i => and_congr_right fun hi => ?_
      have hix : i ≠ x := by
        intro h
        have := (mem_erase.1 (mem_subtype.1 hi)).1
        exact this (congrArg Subtype.val h)
      rw [Function.update_self, Function.update_of_ne hix]
    have e2 : (1 - t ^ 4) ^ H.deg v = ∏ e ∈ s, (1 - t ^ (a e).card) := by
      rw [prod_congr rfl fun e he => by rw [hcard e he], prod_const]
      rfl
    rw [Greedy.cond, e1, e2]
    exact μ_no_block a s ht
  have hgood : ∫ t in (0:ℝ)..1, (1 - t ^ 4) ^ H.deg v ≤ (μ H.V).real Good := by
    rw [measureReal_eq_integral_cond mG x, integral_ν]
    refine intervalIntegral.integral_mono_on zero_le_one ?_ (intervalIntegrable_cond mG x 0 1)
      hcond
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have := (measureReal_mono (μ := μ H.V) hbad).trans_eq (probReal_compl_eq_one_sub mG)
  linarith

theorem integral_one_edge : ∫ t in (0:ℝ)..1, (1 - t ^ 4) ^ 1 = 4 / 5 := by
  simp only [pow_one]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow]
  norm_num

theorem integral_two_edges : ∫ t in (0:ℝ)..1, (1 - t ^ 4) ^ 2 = 32 / 45 := by
  have : ∀ t : ℝ, (1 - t ^ 4) ^ 2 = (1 - 2 * t ^ 4) + t ^ 8 := fun t => by ring
  simp only [this]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_num

/-- degree 1: at most `1/5`, which is below `9/40`; degree 2: at most `13/45` -/
theorem rejection_bound_small {v : ℕ} (hv : v ∈ H.V) :
    (H.deg v = 1 → (μ H.V).real {ω | ¬ A H (rank H ω) v} ≤ 1 / 5 ∧ (1:ℝ) / 5 < 9 / 40) ∧
    (H.deg v = 2 → (μ H.V).real {ω | ¬ A H (rank H ω) v} ≤ 13 / 45) := by
  have h := rejection_bound H hv
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · rw [hd, integral_one_edge] at h
    exact ⟨by linarith, by norm_num⟩
  · rw [hd, integral_two_edges] at h
    linarith

/-! ## 6. The tree recursion -/

noncomputable def bT (d₂ : ℕ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, (1 - s ^ 4) ^ (d₂ - 1)

noncomputable def cT (d₁ d₂ : ℕ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, (1 - bT d₂ s ^ 4) ^ (d₁ - 1)

noncomputable def PT (d₀ d₁ d₂ : ℕ) : ℝ := 1 - ∫ t in (0:ℝ)..1, (1 - cT d₁ d₂ t ^ 4) ^ d₀

theorem bT_continuous (d₂ : ℕ) : Continuous (bT d₂) :=
  intervalIntegral.continuous_primitive
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _) _

theorem cT_continuous (d₁ d₂ : ℕ) : Continuous (cT d₁ d₂) := by
  have := bT_continuous d₂
  exact intervalIntegral.continuous_primitive
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _) _

/-- if `0 ≤ f ≤ t` on `[0,1]` then `1 - f⁴` lies in `[0,1]` -/
theorem base_mem {y t : ℝ} (h : 0 ≤ y ∧ y ≤ t) (ht : t ≤ 1) : 0 ≤ 1 - y ^ 4 ∧ 1 - y ^ 4 ≤ 1 :=
  ⟨sub_nonneg.2 (pow_le_one₀ h.1 (h.2.trans ht)), sub_le_self _ (pow_nonneg h.1 _)⟩

theorem integral_unit_bounds {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ f s ∧ f s ≤ 1) :
    0 ≤ ∫ s in (0:ℝ)..t, f s ∧ ∫ s in (0:ℝ)..t, f s ≤ t := by
  have h' : ∀ s ∈ Set.Icc (0:ℝ) t, 0 ≤ f s ∧ f s ≤ 1 := fun s hs => h s ⟨hs.1, hs.2.trans ht.2⟩
  refine ⟨intervalIntegral.integral_nonneg ht.1 fun s hs => (h' s hs).1, ?_⟩
  have := intervalIntegral.integral_mono_on ht.1 (hf.intervalIntegrable (μ := volume) 0 t)
    (intervalIntegrable_const (c := (1:ℝ))) fun s hs => (h' s hs).2
  simpa using this

theorem bT_mem (d₂ : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ bT d₂ t ∧ bT d₂ t ≤ t := by
  refine integral_unit_bounds (by fun_prop) ht fun s hs => ?_
  have := base_mem ⟨hs.1, le_refl s⟩ hs.2
  exact ⟨pow_nonneg this.1 _, pow_le_one₀ this.1 this.2⟩

theorem cT_mem (d₁ d₂ : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ cT d₁ d₂ t ∧ cT d₁ d₂ t ≤ t := by
  have := bT_continuous d₂
  refine integral_unit_bounds (by fun_prop) ht fun s hs => ?_
  have := base_mem (bT_mem d₂ hs) hs.2
  exact ⟨pow_nonneg this.1 _, pow_le_one₀ this.1 this.2⟩

/-- `P` does not decrease when `d₂` grows -/
theorem PT_mono_d₂ (d₀ d₁ : ℕ) : Monotone (PT d₀ d₁) := by
  intro d₂ d₂' h
  have hb : ∀ s ∈ Set.Icc (0:ℝ) 1, bT d₂' s ≤ bT d₂ s := by
    intro s hs
    refine intervalIntegral.integral_mono_on hs.1
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
    have := base_mem ⟨hu.1, le_refl u⟩ (hu.2.trans hs.2)
    exact pow_le_pow_of_le_one this.1 this.2 (by omega)
  have hc : ∀ t ∈ Set.Icc (0:ℝ) 1, cT d₁ d₂ t ≤ cT d₁ d₂' t := by
    intro t ht
    have c1 := bT_continuous d₂
    have c2 := bT_continuous d₂'
    refine intervalIntegral.integral_mono_on ht.1
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
    have hs1 : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    refine pow_le_pow_left₀ (base_mem (bT_mem d₂ hs1) hs1.2).1 ?_ _
    exact sub_le_sub_left (pow_le_pow_left₀ (bT_mem d₂' hs1).1 (hb s hs1) 4) 1
  have c1 := cT_continuous d₁ d₂
  have c2 := cT_continuous d₁ d₂'
  refine sub_le_sub_left (intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_) 1
  refine pow_le_pow_left₀ (base_mem (cT_mem d₁ d₂' ht) ht.2).1 ?_ _
  exact sub_le_sub_left (pow_le_pow_left₀ (cT_mem d₁ d₂ ht).1 (hc t ht) 4) 1

/-- `P` does not increase when `d₁` grows -/
theorem PT_anti_d₁ (d₀ d₂ : ℕ) : Antitone fun d₁ => PT d₀ d₁ d₂ := by
  intro d₁ d₁' h
  have hc : ∀ t ∈ Set.Icc (0:ℝ) 1, cT d₁' d₂ t ≤ cT d₁ d₂ t := by
    intro t ht
    have c1 := bT_continuous d₂
    refine intervalIntegral.integral_mono_on ht.1
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
    have := base_mem (bT_mem d₂ ⟨hs.1, hs.2.trans ht.2⟩) (hs.2.trans ht.2)
    exact pow_le_pow_of_le_one this.1 this.2 (by omega)
  have c1 := cT_continuous d₁ d₂
  have c2 := cT_continuous d₁' d₂
  refine sub_le_sub_left (intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_) 1
  refine pow_le_pow_left₀ (base_mem (cT_mem d₁ d₂ ht) ht.2).1 ?_ _
  exact sub_le_sub_left (pow_le_pow_left₀ (cT_mem d₁' d₂ ht).1 (hc t ht) 4) 1

/-! ### one level of the tree -/

variable {K : ℕ} (Y : Fin K → Fin 4 → ℝ → Set (ι → ℝ)) (S : Fin K → Fin 4 → Set ι)

/-- no child edge is completely "below": each of the `K` edges has a child outside `Y` -/
def open_ (t : ℝ) : Set (ι → ℝ) := {ω | ∀ k, ∃ l, ω ∉ Y k l t}

/-- the hypotheses on the four children of each of the `K` child edges -/
structure Children (i : ι) (p : ℝ → ℝ) : Prop where
  dep : ∀ k l t, Dep (Y k l t) (S k l)
  meas : ∀ k l, MeasurableSet {q : ℝ × (ι → ℝ) | q.2 ∈ Y k l q.1}
  disj : ∀ k l k' l', (k, l) ≠ (k', l') → Disjoint (S k l) (S k' l')
  off : ∀ k l, i ∉ S k l
  prob : ∀ k l, ∀ t ∈ Set.Icc (0:ℝ) 1, (μ ι).real (Y k l t) = p t

variable {Y S} {i : ι} {p : ℝ → ℝ}

theorem meas_section (h : Children Y S i p) (k : Fin K) (l : Fin 4) (t : ℝ) :
    MeasurableSet (Y k l t) := measurable_prodMk_left (x := t) (h.meas k l)

theorem prob_open (h : Children Y S i p) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (μ ι).real (open_ Y t) = (1 - p t ^ 4) ^ K := by
  set B : Fin K → Set (ι → ℝ) := fun k => ⋂ l ∈ (univ : Finset (Fin 4)), Y k l t with hB
  have mB : ∀ k, MeasurableSet (B k) := fun k =>
    univ.measurableSet_biInter fun l _ => meas_section h k l t
  have pB : ∀ k, (μ ι).real (B k) = p t ^ 4 := by
    intro k
    rw [measureReal_def, hB, indep_family (fun l => Y k l t) (S k) univ (fun l _ => h.dep k l t)
      (fun l _ => meas_section h k l t)
      (fun l _ l' _ hl => h.disj k l k l' (by simpa using hl)), ENNReal.toReal_prod]
    simp only [← measureReal_def, h.prob k _ t ht, prod_const, card_univ, Fintype.card_fin]
  have e : open_ Y t = ⋂ k ∈ (univ : Finset (Fin K)), (B k)ᶜ := by
    ext ω; simp [open_, hB]
  have hdep : ∀ k, Dep (B k)ᶜ (⋃ l, S k l) := by
    intro k ω ω' hω
    simp only [Set.mem_compl_iff, hB, Set.mem_iInter]
    refine not_congr (forall₂_congr fun l _ => h.dep k l t ω ω' fun j hj => hω j ?_)
    exact Set.mem_iUnion.2 ⟨l, hj⟩
  rw [e, measureReal_def, indep_family (fun k => (B k)ᶜ) (fun k => ⋃ l, S k l) univ
    (fun k _ => hdep k) (fun k _ => (mB k).compl) ?_, ENNReal.toReal_prod]
  · simp only [← measureReal_def, probReal_compl_eq_one_sub (mB _), pB, prod_const, card_univ,
      Fintype.card_fin]
  · intro k _ k' _ hk
    simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
    intro l l'
    exact h.disj _ _ _ _ fun e => hk (Prod.ext_iff.1 e).1

/-- the event at the parent: its label is below `u` and no child edge blocks it -/
def node (Y : Fin K → Fin 4 → ℝ → Set (ι → ℝ)) (i : ι) (u : ℝ) : Set (ι → ℝ) :=
  {ω | ω i < u ∧ ω ∈ open_ Y (ω i)}

theorem meas_open (h : Children Y S i p) :
    MeasurableSet {ω : ι → ℝ | ω ∈ open_ Y (ω i)} := by
  have e : {ω : ι → ℝ | ω ∈ open_ Y (ω i)} =
      ⋂ k, ⋃ l, ((fun ω : ι → ℝ => (ω i, ω)) ⁻¹' {q | q.2 ∈ Y k l q.1})ᶜ := by
    ext ω; simp [open_]
  rw [e]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun l =>
    (((measurable_pi_apply i).prodMk measurable_id) (h.meas k l)).compl

theorem cond_open (h : Children Y S i p) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Greedy.cond {ω : ι → ℝ | ω ∈ open_ Y (ω i)} i t = (1 - p t ^ 4) ^ K := by
  have e : {ω : ι → ℝ | Function.update ω i t ∈ {ω : ι → ℝ | ω ∈ open_ Y (ω i)}} =
      open_ Y t := by
    ext ω
    simp only [Set.mem_setOf_eq, Function.update_self, open_]
    refine forall_congr' fun k => exists_congr fun l => not_congr (h.dep k l t _ _ fun j hj => ?_)
    exact Function.update_of_ne (fun hji => h.off k l (by rw [← hji]; exact hj)) _ _
  rw [Greedy.cond, e, prob_open h ht]

theorem prob_root (h : Children Y S i p) :
    (μ ι).real {ω : ι → ℝ | ω ∈ open_ Y (ω i)} = ∫ t in (0:ℝ)..1, (1 - p t ^ 4) ^ K := by
  rw [measureReal_eq_integral_cond (meas_open h) i, integral_ν]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact cond_open h ht

theorem prob_node (h : Children Y S i p) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (μ ι).real (node Y i u) = ∫ t in (0:ℝ)..u, (1 - p t ^ 4) ^ K := by
  have mL : MeasurableSet {ω : ι → ℝ | ω i < u} :=
    measurableSet_lt (measurable_pi_apply i) measurable_const
  have mN : MeasurableSet (node Y i u) := mL.inter (meas_open h)
  have e : (fun t => Greedy.cond (node Y i u) i t) =
      (Set.Iio u).indicator (Greedy.cond {ω : ι → ℝ | ω ∈ open_ Y (ω i)} i) := by
    funext t
    by_cases ht : t < u
    · rw [Set.indicator_of_mem (show t ∈ Set.Iio u from ht)]
      unfold Greedy.cond
      congr 1
      ext ω
      simp [node, ht]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Iio u from ht)]
      have : {ω : ι → ℝ | Function.update ω i t ∈ node Y i u} = ∅ := by
        ext ω; simp [node, ht]
      rw [Greedy.cond, this, measureReal_empty]
  have eI : Set.Iio u ∩ Set.Icc 0 1 = Set.Ico 0 u := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, (h.2.trans_le hu.2).le⟩⟩
  rw [measureReal_eq_integral_cond mN i, e, integral_indicator measurableSet_Iio, ν,
    Measure.restrict_restrict measurableSet_Iio, eI, intervalIntegral.integral_of_le hu.1,
    integral_Ico_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  exact cond_open h ⟨ht.1.le, ht.2.trans hu.2⟩

theorem dep_node (h : Children Y S i p) (u : ℝ) :
    Dep (node Y i u) (insert i (⋃ k, ⋃ l, S k l)) := by
  intro ω ω' hω
  have hi : ω i = ω' i := hω i (Set.mem_insert _ _)
  simp only [node, open_, Set.mem_setOf_eq, hi]
  refine and_congr_right fun _ => forall_congr' fun k => exists_congr fun l =>
    not_congr (h.dep k l _ _ _ fun j hj => hω j (Set.mem_insert_of_mem _ ?_))
  exact Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨l, hj⟩⟩

theorem meas_node (h : Children Y S i p) :
    MeasurableSet {q : ℝ × (ι → ℝ) | q.2 ∈ node Y i q.1} :=
  (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst).inter
    (measurable_snd (meas_open h))

/-! ### the tree inside a hypergraph -/

/-- the positions of a tree of depth 3: `m₀` edges at the root, `m₁` child edges at each vertex of
depth 1, `m₂` at each vertex of depth 2, four new vertices per edge -/
abbrev I₁ (m₀ : ℕ) := Fin m₀ × Fin 4
abbrev I₂ (m₀ m₁ : ℕ) := I₁ m₀ × (Fin m₁ × Fin 4)
abbrev I₃ (m₀ m₁ m₂ : ℕ) := I₂ m₀ m₁ × (Fin m₂ × Fin 4)
abbrev Pos (m₀ m₁ m₂ : ℕ) := Unit ⊕ I₁ m₀ ⊕ I₂ m₀ m₁ ⊕ I₃ m₀ m₁ m₂

/-- the radius-3 ball around `φ root` is a tree with degrees `d₀`, `d₁`, `d₂` -/
structure TreeBall (d₀ d₁ d₂ : ℕ) where
  φ : Pos d₀ (d₁ - 1) (d₂ - 1) → ℕ
  inj : Function.Injective φ
  memV : ∀ x, φ x ∈ H.V
  root : H.E.filter (fun e => φ (.inl ()) ∈ e) =
    univ.image fun a : Fin d₀ => insert (φ (.inl ())) (univ.image fun j => φ (.inr (.inl (a, j))))
  one : ∀ x : I₁ d₀, H.E.filter (fun e => φ (.inr (.inl x)) ∈ e) =
    insert (insert (φ (.inl ())) (univ.image fun j => φ (.inr (.inl (x.1, j)))))
      (univ.image fun k : Fin (d₁ - 1) =>
        insert (φ (.inr (.inl x))) (univ.image fun l => φ (.inr (.inr (.inl (x, k, l))))))
  two : ∀ y : I₂ d₀ (d₁ - 1), H.E.filter (fun e => φ (.inr (.inr (.inl y))) ∈ e) =
    insert (insert (φ (.inr (.inl y.1)))
        (univ.image fun l => φ (.inr (.inr (.inl (y.1, y.2.1, l))))))
      (univ.image fun m : Fin (d₂ - 1) =>
        insert (φ (.inr (.inr (.inl y))))
          (univ.image fun n => φ (.inr (.inr (.inr (y, m, n))))))

variable {H} {d₀ d₁ d₂ : ℕ}

/-- `T B u` when the edges at `u` are a parent edge, which cannot block, and child edges -/
theorem T_of_edges {lam : ℕ → ℕ} {B : ℕ → Prop} {u z : ℕ} {par : Finset ℕ} {K : ℕ}
    (c : Fin K → Fin 4 → ℕ) (hz : z ∈ par) (hzu : z ≠ u) (hlt : ¬ lam z < lam u)
    (hE : H.E.filter (fun e => u ∈ e) =
      insert par (univ.image fun k => insert u (univ.image (c k))))
    (hc : ∀ k l, c k l ≠ u) :
    T H lam B u ↔ ∀ k, ∃ l, ¬ (lam (c k l) < lam u ∧ B (c k l)) := by
  have mem : ∀ e, e ∈ H.E ∧ u ∈ e ↔ e = par ∨ ∃ k, insert u (univ.image (c k)) = e := by
    intro e
    rw [← mem_filter (p := fun e => u ∈ e), hE]
    simp
  have erase : ∀ k, (insert u (univ.image (c k))).erase u = univ.image (c k) := by
    intro k
    refine erase_insert fun h => ?_
    obtain ⟨l, -, hl⟩ := mem_image.1 h
    exact hc k l hl
  constructor
  · intro h k
    by_contra hk
    push Not at hk
    have := (mem _).2 (Or.inr ⟨k, rfl⟩)
    refine h ⟨_, this.1, this.2, fun w hw => ?_⟩
    rw [erase] at hw
    obtain ⟨l, -, rfl⟩ := mem_image.1 hw
    exact hk l
  · rintro h ⟨e, he, hue, hw⟩
    rcases (mem e).1 ⟨he, hue⟩ with rfl | ⟨k, rfl⟩
    · exact hlt (hw z (mem_erase.2 ⟨hzu, hz⟩)).1
    · obtain ⟨l, hl⟩ := h k
      refine hl (hw _ ?_)
      rw [erase]
      exact mem_image_of_mem _ (mem_univ _)

variable (B : TreeBall H d₀ d₁ d₂)

/-- the coordinate of a tree position -/
def TreeBall.co (x : Pos d₀ (d₁ - 1) (d₂ - 1)) : H.V := ⟨B.φ x, B.memV x⟩

theorem TreeBall.co_inj : Function.Injective B.co := fun _ _ h => B.inj (congrArg Subtype.val h)

/-- depth 3: label below `t` -/
def TreeBall.Y₃ (z : I₃ d₀ (d₁ - 1) (d₂ - 1)) (t : ℝ) : Set (H.V → ℝ) :=
  {ω | ω (B.co (.inr (.inr (.inr z)))) < t}

/-- depth 2 -/
def TreeBall.Y₂ (y : I₂ d₀ (d₁ - 1)) : ℝ → Set (H.V → ℝ) :=
  node (fun m n => B.Y₃ (y, m, n)) (B.co (.inr (.inr (.inl y))))

/-- depth 1 -/
def TreeBall.Y₁ (x : I₁ d₀) : ℝ → Set (H.V → ℝ) :=
  node (fun k l => B.Y₂ (x, k, l)) (B.co (.inr (.inl x)))

def TreeBall.S₂ (y : I₂ d₀ (d₁ - 1)) : Set H.V :=
  insert (B.co (.inr (.inr (.inl y))))
    (⋃ m, ⋃ n, {B.co (.inr (.inr (.inr (y, m, n))))})

def TreeBall.S₁ (x : I₁ d₀) : Set H.V :=
  insert (B.co (.inr (.inl x))) (⋃ k, ⋃ l, B.S₂ (x, k, l))

theorem TreeBall.mem_S₂ {y : I₂ d₀ (d₁ - 1)} {w : H.V} (h : w ∈ B.S₂ y) :
    w = B.co (.inr (.inr (.inl y))) ∨ ∃ mn, w = B.co (.inr (.inr (.inr (y, mn)))) := by
  rcases h with h | h
  · exact Or.inl h
  · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at h
    obtain ⟨m, n, h⟩ := h
    exact Or.inr ⟨(m, n), h⟩

theorem TreeBall.mem_S₁ {x : I₁ d₀} {w : H.V} (h : w ∈ B.S₁ x) :
    w = B.co (.inr (.inl x)) ∨ ∃ kl, w ∈ B.S₂ (x, kl) := by
  rcases h with h | h
  · exact Or.inl h
  · simp only [Set.mem_iUnion] at h
    obtain ⟨k, l, h⟩ := h
    exact Or.inr ⟨(k, l), h⟩

theorem TreeBall.S₂_disj {y y' : I₂ d₀ (d₁ - 1)} (h : y ≠ y') :
    Disjoint (B.S₂ y) (B.S₂ y') := by
  refine Set.disjoint_left.2 fun w hw hw' => h ?_
  rcases B.mem_S₂ hw with rfl | ⟨a, rfl⟩ <;> rcases B.mem_S₂ hw' with e | ⟨b, e⟩ <;>
    have e' := B.co_inj e <;> simp_all

theorem TreeBall.S₁_disj {x x' : I₁ d₀} (h : x ≠ x') : Disjoint (B.S₁ x) (B.S₁ x') := by
  refine Set.disjoint_left.2 fun w hw hw' => h ?_
  rcases B.mem_S₁ hw with h1 | ⟨a, h1⟩ <;> rcases B.mem_S₁ hw' with h2 | ⟨b, h2⟩
  · have e := B.co_inj (h1.symm.trans h2)
    simpa using e
  · subst h1
    rcases B.mem_S₂ h2 with e | ⟨c, e⟩ <;> have e' := B.co_inj e <;> simp at e'
  · subst h2
    rcases B.mem_S₂ h1 with e | ⟨c, e⟩ <;> have e' := B.co_inj e <;> simp at e'
  · rcases B.mem_S₂ h1 with e | ⟨c, e⟩ <;> rcases B.mem_S₂ h2 with f | ⟨g, f⟩ <;>
      have e' := B.co_inj (e.symm.trans f) <;> simp at e'
    · exact e'.1
    · exact e'.1.1

theorem TreeBall.children₃ (y : I₂ d₀ (d₁ - 1)) :
    Children (fun m n => B.Y₃ (y, m, n)) (fun m n => {B.co (.inr (.inr (.inr (y, m, n))))})
      (B.co (.inr (.inr (.inl y)))) (fun t => t) where
  dep m n t ω ω' h := by simp [TreeBall.Y₃, h _ rfl]
  meas m n := measurableSet_lt ((measurable_pi_apply _).comp measurable_snd) measurable_fst
  disj m n m' n' h := by
    refine Set.disjoint_singleton.2 fun e => h ?_
    have := B.co_inj e
    simp at this
    exact Prod.ext this.1 this.2
  off m n h := by
    have := B.co_inj h
    simp at this
  prob m n t ht := μ_coord_lt _ ht

theorem TreeBall.children₂ (x : I₁ d₀) :
    Children (fun k l => B.Y₂ (x, k, l)) (fun k l => B.S₂ (x, k, l))
      (B.co (.inr (.inl x))) (bT d₂) where
  dep k l t := dep_node (B.children₃ (x, k, l)) t
  meas k l := meas_node (B.children₃ (x, k, l))
  disj k l k' l' h := B.S₂_disj fun e => h (by simpa using (Prod.ext_iff.1 e).2)
  off k l h := by
    rcases B.mem_S₂ h with e | ⟨c, e⟩ <;> have e' := B.co_inj e <;> simp at e'
  prob k l _ ht := prob_node (B.children₃ (x, k, l)) ht

theorem TreeBall.children₁ :
    Children (fun a j => B.Y₁ (a, j)) (fun a j => B.S₁ (a, j)) (B.co (.inl ())) (cT d₁ d₂) where
  dep a j t := dep_node (B.children₂ (a, j)) t
  meas a j := meas_node (B.children₂ (a, j))
  disj a j a' j' h := B.S₁_disj h
  off a j h := by
    rcases B.mem_S₁ h with e | ⟨c, hc⟩
    · have e' := B.co_inj e
      simp at e'
    · rcases B.mem_S₂ hc with e | ⟨c', e⟩ <;> have e' := B.co_inj e <;> simp at e'
  prob a j _ ht := prob_node (B.children₂ (a, j)) ht

/-- `A₃` at the root is the event "no child edge blocks" of the tree -/
theorem TreeBall.Ak_three (ω : H.V → ℝ) :
    Ak H (rank H ω) 3 (B.φ (.inl ())) ↔
      ω ∈ open_ (fun a j => B.Y₁ (a, j)) (ω (B.co (.inl ()))) := by
  have lt : ∀ x y, (rank H ω (B.φ x) < rank H ω (B.φ y) ↔ ω (B.co x) < ω (B.co y)) := by
    intro x y
    rw [rank_lt_iff ω (B.memV x), val_of_mem ω (B.memV x), val_of_mem ω (B.memV y)]
    rfl
  have ne : ∀ x y, x ≠ y → B.φ x ≠ B.φ y := fun x y h e => h (B.inj e)
  have h1 : ∀ y : I₂ d₀ (d₁ - 1), ω (B.co (.inr (.inr (.inl y)))) < ω (B.co (.inr (.inl y.1))) →
      (Ak H (rank H ω) 1 (B.φ (.inr (.inr (.inl y)))) ↔
        ω ∈ open_ (fun m n => B.Y₃ (y, m, n)) (ω (B.co (.inr (.inr (.inl y)))))) := by
    intro y hy
    refine (T_of_edges (fun m n => B.φ (.inr (.inr (.inr (y, m, n)))))
      (z := B.φ (.inr (.inl y.1))) (mem_insert_self _ _) (ne _ _ (by simp))
      (fun h => lt_asymm hy ((lt _ _).1 h)) (B.two y) (fun m n => ne _ _ (by simp))).trans ?_
    refine forall_congr' fun m => exists_congr fun n => ?_
    simp only [Ak, and_true, lt, TreeBall.Y₃, Set.mem_setOf_eq]
  have h2 : ∀ x : I₁ d₀, ω (B.co (.inr (.inl x))) < ω (B.co (.inl ())) →
      (Ak H (rank H ω) 2 (B.φ (.inr (.inl x))) ↔
        ω ∈ open_ (fun k l => B.Y₂ (x, k, l)) (ω (B.co (.inr (.inl x))))) := by
    intro x hx
    refine (T_of_edges (fun k l => B.φ (.inr (.inr (.inl (x, k, l)))))
      (z := B.φ (.inl ())) (mem_insert_self _ _) (ne _ _ (by simp))
      (fun h => lt_asymm hx ((lt _ _).1 h)) (B.one x) (fun k l => ne _ _ (by simp))).trans ?_
    refine forall_congr' fun k => exists_congr fun l => not_congr ?_
    simp only [TreeBall.Y₂, node, Set.mem_setOf_eq, lt]
    exact and_congr_right fun h => h1 (x, k, l) h
  have mem : ∀ e, e ∈ H.E ∧ B.φ (.inl ()) ∈ e ↔
      ∃ a : Fin d₀, insert (B.φ (.inl ())) (univ.image fun j => B.φ (.inr (.inl (a, j)))) = e := by
    intro e
    rw [← mem_filter (p := fun e => B.φ (.inl ()) ∈ e), B.root]
    simp
  have erase : ∀ a : Fin d₀,
      (insert (B.φ (.inl ())) (univ.image fun j => B.φ (.inr (.inl (a, j))))).erase
        (B.φ (.inl ())) = univ.image fun j => B.φ (.inr (.inl (a, j))) := by
    intro a
    refine erase_insert fun h => ?_
    obtain ⟨j, -, hj⟩ := mem_image.1 h
    exact ne _ _ (by simp) hj
  have key : ∀ x : I₁ d₀,
      (rank H ω (B.φ (.inr (.inl x))) < rank H ω (B.φ (.inl ())) ∧
        Ak H (rank H ω) 2 (B.φ (.inr (.inl x)))) ↔ ω ∈ B.Y₁ x (ω (B.co (.inl ()))) := by
    intro x
    simp only [TreeBall.Y₁, node, Set.mem_setOf_eq, lt]
    exact and_congr_right fun h => h2 x h
  change T H (rank H ω) (Ak H (rank H ω) 2) (B.φ (.inl ())) ↔ _
  constructor
  · intro h a
    by_contra ha
    push Not at ha
    have := (mem _).2 ⟨a, rfl⟩
    refine h ⟨_, this.1, this.2, fun w hw => ?_⟩
    rw [erase] at hw
    obtain ⟨j, -, rfl⟩ := mem_image.1 hw
    exact (key (a, j)).2 (ha j)
  · rintro h ⟨e, he, hue, hw⟩
    obtain ⟨a, rfl⟩ := (mem e).1 ⟨he, hue⟩
    obtain ⟨j, hj⟩ := h a
    refine hj ((key (a, j)).1 (hw _ ?_))
    rw [erase]
    exact mem_image_of_mem _ (mem_univ _)

/-- **tree recursion**: if the radius-3 ball around `v` is a tree with degrees `d₀, d₁, d₂`, the
probability that `A₃(v)` is false is `P(d₀, d₁, d₂)` -/
theorem TreeBall.prob_A₃ :
    (μ H.V).real {ω | ¬ Ak H (rank H ω) 3 (B.φ (.inl ()))} = PT d₀ d₁ d₂ := by
  have e : {ω : H.V → ℝ | ¬ Ak H (rank H ω) 3 (B.φ (.inl ()))} =
      {ω : H.V → ℝ | ω ∈ open_ (fun a j => B.Y₁ (a, j)) (ω (B.co (.inl ())))}ᶜ := by
    ext ω
    exact not_congr (B.Ak_three ω)
  rw [e, probReal_compl_eq_one_sub (meas_open B.children₁), prob_root B.children₁]
  rfl

end Prob

end Hypergraph.Greedy5
