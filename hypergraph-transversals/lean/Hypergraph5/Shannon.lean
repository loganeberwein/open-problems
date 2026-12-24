import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Shannon's theorem

A multigraph of maximum degree `Δ` has a proper edge colouring with `⌊3Δ/2⌋` colours.
-/

namespace Shannon

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] (ends : ι → Finset α)

/-- `c` is a proper colouring of the edges `E` -/
def Proper (E : Finset ι) (c : ι → ℕ) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ x ∈ ends e, x ∈ ends f → c e ≠ c f

/-- colour `a` is not used at `x` -/
def Free (E : Finset ι) (c : ι → ℕ) (x : α) (a : ℕ) : Prop :=
  ∀ e ∈ E, x ∈ ends e → c e ≠ a

theorem three_low {β : Type*} [Fintype β] [DecidableEq β] (G : SimpleGraph β) [DecidableRel G.Adj]
    (hc : G.Connected) (h2 : ∀ v, G.degree v ≤ 2) (u v w : β) (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hu : G.degree u ≤ 1) (hv : G.degree v ≤ 1) (hw : G.degree w ≤ 1) : False := by
  have hsum : ∑ x, G.degree x + 3 ≤ ∑ _x : β, 2 := by
    have h3 : ({u, v, w} : Finset β).card = 3 := card_eq_three.2 ⟨u, v, w, huv, huw, hvw, rfl⟩
    have h1 : ∑ x, (G.degree x + if x ∈ ({u, v, w} : Finset β) then 1 else 0) ≤ ∑ _x : β, 2 := by
      refine sum_le_sum fun x _ => ?_
      split
      · rename_i hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      · exact h2 x
    rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter, h3] at h1
    simpa using h1
  have hE := G.sum_degrees_eq_twice_card_edges
  have hV := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hV
  rw [sum_const, card_univ, smul_eq_mul] at hsum
  omega

/-- the graph formed by the edges coloured `a` or `b` -/
def kempe (E : Finset ι) (c : ι → ℕ) (a b : ℕ) : SimpleGraph α :=
  SimpleGraph.fromRel fun x y => ∃ e ∈ E, (c e = a ∨ c e = b) ∧ x ∈ ends e ∧ y ∈ ends e

variable {ends}

/-- the Kempe component of `w` for the colours `a`, `b`, and the swapped colouring -/
theorem swap_exists (E : Finset ι) (c : ι → ℕ) (h2 : ∀ e ∈ E, (ends e).card = 2)
    (hp : Proper ends E c) (a b : ℕ) (w : α) :
    ∃ c' : ι → ℕ, Proper ends E c' ∧
      (∀ e ∈ E, c e ≠ a → c e ≠ b → c' e = c e) ∧
      (∀ e ∈ E, (c e = a ∨ c e = b) → c' e = c e ∨ c' e = a ∨ c' e = b) ∧
      (∀ x, ¬(kempe ends E c a b).Reachable w x → ∀ e ∈ E, x ∈ ends e → c' e = c e) ∧
      (∀ x, (kempe ends E c a b).Reachable w x → ∀ e ∈ E, x ∈ ends e →
        c' e = Equiv.swap a b (c e)) ∧
      (∀ u v : α, u ≠ v → u ≠ w → v ≠ w → (kempe ends E c a b).Reachable w u →
        (kempe ends E c a b).Reachable w v →
        (Free ends E c u a ∨ Free ends E c u b) → (Free ends E c v a ∨ Free ends E c v b) →
        (Free ends E c w a ∨ Free ends E c w b) → False) := by
  classical
  set G : SimpleGraph α := kempe ends E c a b with hG
  have adj : ∀ x y, G.Adj x y ↔
      x ≠ y ∧ ∃ e ∈ E, (c e = a ∨ c e = b) ∧ x ∈ ends e ∧ y ∈ ends e := by
    intro x y
    rw [hG, kempe, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, h | ⟨e, he, hc, hy, hx⟩⟩
      · exact ⟨hne, h⟩
      · exact ⟨hne, e, he, hc, hx, hy⟩
    · rintro ⟨hne, h⟩
      exact ⟨hne, Or.inl h⟩
  set S : α → Prop := fun x => G.Reachable w x with hS
  -- the two ends of an `a`/`b` edge are both in `S` or both outside
  have closed : ∀ e ∈ E, (c e = a ∨ c e = b) → ∀ x ∈ ends e, ∀ y ∈ ends e, S x → S y := by
    intro e he hc x hx y hy hxS
    by_cases hxy : x = y
    · exact hxy ▸ hxS
    exact hxS.trans (SimpleGraph.Adj.reachable ((adj x y).2 ⟨hxy, e, he, hc, hx, hy⟩))
  set c' : ι → ℕ := fun e => if ∃ x ∈ ends e, S x then Equiv.swap a b (c e) else c e with hc'
  have other : ∀ k, k ≠ a → k ≠ b → Equiv.swap a b k = k := fun k h1 h2 =>
    Equiv.swap_apply_of_ne_of_ne h1 h2
  have inS : ∀ x, S x → ∀ e ∈ E, x ∈ ends e → c' e = Equiv.swap a b (c e) := by
    intro x hx e _ hxe
    exact if_pos ⟨x, hxe, hx⟩
  have outS : ∀ x, ¬S x → ∀ e ∈ E, x ∈ ends e → c' e = c e := by
    intro x hx e he hxe
    simp only [hc']
    split
    · rename_i h
      obtain ⟨y, hy, hyS⟩ := h
      by_cases hc : c e = a ∨ c e = b
      · exact absurd (closed e he hc y hy x hxe hyS) hx
      · push Not at hc
        exact other _ hc.1 hc.2
    · rfl
  refine ⟨c', ?_, ?_, ?_, outS, inS, ?_⟩
  · intro e he f hf hne x hxe hxf
    by_cases hx : S x
    · rw [inS x hx e he hxe, inS x hx f hf hxf]
      exact fun h => hp e he f hf hne x hxe hxf ((Equiv.swap a b).injective h)
    · rw [outS x hx e he hxe, outS x hx f hf hxf]
      exact hp e he f hf hne x hxe hxf
  · intro e _ h1 h2
    simp only [hc']
    split
    · exact other _ h1 h2
    · rfl
  · intro e _ h
    simp only [hc']
    split
    · rcases h with h | h
      · exact Or.inr (Or.inr (by rw [h, Equiv.swap_apply_left]))
      · exact Or.inr (Or.inl (by rw [h, Equiv.swap_apply_right]))
    · exact Or.inl rfl
  · intro u v huv huw hvw hu hv fu fv fw
    -- the component of `w` is a connected graph of maximum degree two
    have hfin : ∀ x, S x → x ≠ w → ∃ e ∈ E, (c e = a ∨ c e = b) ∧ x ∈ ends e := by
      intro x hx hne
      obtain ⟨p⟩ := hx.symm
      cases p with
      | nil => exact absurd rfl hne
      | cons h _ =>
        obtain ⟨-, e, he, hc, hxe, -⟩ := (adj _ _).1 h
        exact ⟨e, he, hc, hxe⟩
    set V : Finset α := insert w (E.biUnion ends) with hV
    have hSV : ∀ x, S x → x ∈ V := by
      intro x hx
      by_cases hne : x = w
      · exact hne ▸ mem_insert_self _ _
      obtain ⟨e, he, -, hxe⟩ := hfin x hx hne
      exact mem_insert_of_mem (mem_biUnion.2 ⟨e, he, hxe⟩)
    set W : Finset α := V.filter S with hW
    have memW : ∀ x, x ∈ W ↔ S x := fun x => by
      rw [hW, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSV x h, h⟩⟩
    have nb : ∀ x y, G.Adj x y → ∃ e ∈ E, (c e = a ∨ c e = b) ∧ x ∈ ends e ∧ ends e = {x, y} := by
      intro x y h
      obtain ⟨hne, e, he, hc, hx, hy⟩ := (adj x y).1 h
      refine ⟨e, he, hc, hx, (eq_of_subset_of_card_le ?_ ?_).symm⟩
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [h2 e he, card_pair hne]
    set H : SimpleGraph W := G.induce (W : Set α) with hH
    have hcon : H.Connected := by
      have hwW : w ∈ W := (memW w).2 (SimpleGraph.Reachable.refl w)
      have key : ∀ x (p : G.Walk w x), ∃ hx : x ∈ W, H.Reachable ⟨w, hwW⟩ ⟨x, hx⟩ := by
        intro x p
        have gen : ∀ {s t} (p : G.Walk s t) (hs : s ∈ W), H.Reachable ⟨w, hwW⟩ ⟨s, hs⟩ →
            ∃ ht : t ∈ W, H.Reachable ⟨w, hwW⟩ ⟨t, ht⟩ := by
          intro s t p
          induction p with
          | nil => exact fun hs h => ⟨hs, h⟩
          | @cons s m t hadj _ ih =>
            intro hs h
            have hm : m ∈ W := (memW m).2 (((memW s).1 hs).trans hadj.reachable)
            exact ih hm (h.trans (SimpleGraph.Adj.reachable (show H.Adj ⟨s, hs⟩ ⟨m, hm⟩ from hadj)))
        exact gen p hwW (SimpleGraph.Reachable.refl _)
      have : Nonempty W := ⟨⟨w, hwW⟩⟩
      refine ⟨fun x y => ?_⟩
      have r : ∀ z : W, H.Reachable ⟨w, hwW⟩ z := by
        intro z
        obtain ⟨p⟩ := (memW z.1).1 z.2
        exact (key z.1 p).2
      exact (r x).symm.trans (r y)
    -- degrees are bounded by the number of edges of colour `a` or `b`
    have deg : ∀ (x : W) (cs : Finset ℕ), (∀ y : W, H.Adj x y →
        ∃ e ∈ E, c e ∈ cs ∧ x.1 ∈ ends e ∧ ends e = {x.1, y.1}) → H.degree x ≤ cs.card := by
      intro x cs h
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have h' : ∀ y ∈ H.neighborFinset x, ∃ e, e ∈ E ∧ c e ∈ cs ∧ x.1 ∈ ends e ∧
          ends e = {x.1, y.1} := by
        intro y hy
        obtain ⟨e, he⟩ := h y ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)
        exact ⟨e, he.1, he.2⟩
      have hpick : ∀ y ∈ H.neighborFinset x, ∃ k ∈ cs, ∃ e ∈ E, c e = k ∧ x.1 ∈ ends e ∧
          ends e = {x.1, y.1} := by
        intro y hy
        obtain ⟨e, he, hk, hx, hee⟩ := h' y hy
        exact ⟨c e, hk, e, he, rfl, hx, hee⟩
      choose! g hg1 hg2 using hpick
      refine card_le_card_of_injOn g (fun y hy => hg1 y hy) ?_
      intro y hy z hz hyz
      obtain ⟨e, he, hce, hxe, hee⟩ := hg2 y hy
      obtain ⟨f, hf, hcf, hxf, hff⟩ := hg2 z hz
      have hef : e = f := by
        by_contra hne
        exact hp e he f hf hne x.1 hxe hxf (by rw [hce, hcf, hyz])
      have hne : x.1 ≠ y.1 := fun h => (SimpleGraph.mem_neighborFinset _ _ _ |>.1 hy).ne
        (Subtype.ext h)
      have : y.1 ∈ ({x.1, z.1} : Finset α) := by
        rw [← hff, ← hef, hee]; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact absurd h.symm hne
      · exact Subtype.ext h
    have nbW : ∀ x y : W, H.Adj x y →
        ∃ e ∈ E, (c e = a ∨ c e = b) ∧ x.1 ∈ ends e ∧ ends e = {x.1, y.1} :=
      fun x y h => nb x.1 y.1 h
    have d2 : ∀ x : W, H.degree x ≤ 2 := by
      intro x
      refine le_trans (deg x {a, b} fun y hy => ?_) card_le_two
      obtain ⟨e, he, hc, h⟩ := nbW x y hy
      exact ⟨e, he, by simpa using hc, h⟩
    have d1 : ∀ x : W, (Free ends E c x.1 a ∨ Free ends E c x.1 b) → H.degree x ≤ 1 := by
      intro x hx
      rcases hx with hx | hx
      · refine le_trans (deg x {b} fun y hy => ?_) (card_singleton b).le
        obtain ⟨e, he, hc, hxe, h⟩ := nbW x y hy
        exact ⟨e, he, mem_singleton.2 (hc.resolve_left (hx e he hxe)), hxe, h⟩
      · refine le_trans (deg x {a} fun y hy => ?_) (card_singleton a).le
        obtain ⟨e, he, hc, hxe, h⟩ := nbW x y hy
        exact ⟨e, he, mem_singleton.2 (hc.resolve_right (hx e he hxe)), hxe, h⟩
    have hwW : w ∈ W := (memW w).2 (SimpleGraph.Reachable.refl w)
    have huW : u ∈ W := (memW u).2 hu
    have hvW : v ∈ W := (memW v).2 hv
    exact three_low H hcon d2 ⟨u, huW⟩ ⟨v, hvW⟩ ⟨w, hwW⟩ (fun h => huv (congrArg Subtype.val h))
      (fun h => huw (congrArg Subtype.val h)) (fun h => hvw (congrArg Subtype.val h))
      (d1 _ fu) (d1 _ fv) (d1 _ fw)

/-- **Shannon's theorem.** -/
theorem shannon (Δ : ℕ) (E : Finset ι) (h2 : ∀ e ∈ E, (ends e).card = 2)
    (hΔ : ∀ x, (E.filter fun e => x ∈ ends e).card ≤ Δ) :
    ∃ c : ι → ℕ, (∀ e ∈ E, c e < 3 * Δ / 2) ∧ Proper ends E c := by
  induction E using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp [Proper]⟩
  | @insert e0 E he0 ih =>
    set K := 3 * Δ / 2 with hK
    obtain ⟨c, hlt, hp⟩ := ih (fun e he => h2 e (mem_insert_of_mem he)) (fun x =>
      le_trans (card_le_card (filter_subset_filter _ (subset_insert _ _))) (hΔ x))
    have h2E : ∀ e ∈ E, (ends e).card = 2 := fun e he => h2 e (mem_insert_of_mem he)
    obtain ⟨u, v, huv, hends⟩ := card_eq_two.1 (h2 e0 (mem_insert_self _ _))
    -- giving `e0` a colour free at both ends finishes
    have finish : ∀ c : ι → ℕ, (∀ e ∈ E, c e < K) → Proper ends E c → ∀ k < K,
        Free ends E c u k → Free ends E c v k →
        ∃ c : ι → ℕ, (∀ e ∈ insert e0 E, c e < K) ∧ Proper ends (insert e0 E) c := by
      intro c hlt hp k hk fu fv
      have fr : ∀ f ∈ E, ∀ x ∈ ends e0, x ∈ ends f → c f ≠ k := by
        intro f hf x hx hxf
        rw [hends] at hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [fu f hf hxf, fv f hf hxf]
      refine ⟨Function.update c e0 k, fun e he => ?_, fun e he f hf hne x hxe hxf => ?_⟩
      · rcases mem_insert.1 he with rfl | he
        · simpa using hk
        · rw [Function.update_of_ne (fun h : e = e0 => he0 (h ▸ he))]; exact hlt e he
      · have old : ∀ g ∈ E, Function.update c e0 k g = c g := fun g hg =>
          Function.update_of_ne (fun h : g = e0 => he0 (h ▸ hg)) _ _
        rcases mem_insert.1 he with rfl | he'
        · have hf' : f ∈ E := (mem_insert.1 hf).resolve_left (Ne.symm hne)
          rw [Function.update_self, old f hf']
          exact fun h => fr f hf' x hxe hxf h.symm
        rcases mem_insert.1 hf with rfl | hf'
        · rw [Function.update_self, old e he']
          exact fr e he' x hxf hxe
        rw [old e he', old f hf']
        exact hp e he' f hf' hne x hxe hxf
    -- the free colours
    let M : α → Finset ℕ := fun x => (range K) \ (E.filter fun e => x ∈ ends e).image c
    have memM : ∀ x k, k ∈ M x ↔ k < K ∧ Free ends E c x k := by
      intro x k
      simp only [M, mem_sdiff, mem_range, mem_image, mem_filter, not_exists, not_and, and_imp,
        Free]
    have cardM : ∀ x, K - (E.filter fun e => x ∈ ends e).card ≤ (M x).card := by
      intro x
      have := le_card_sdiff ((E.filter fun e => x ∈ ends e).image c) (range K)
      rw [card_range] at this
      exact le_trans (Nat.sub_le_sub_left card_image_le _) this
    have degE : ∀ x, x ∈ ends e0 → (E.filter fun e => x ∈ ends e).card + 1 ≤ Δ := by
      intro x hx
      have := hΔ x
      rw [filter_insert, if_pos hx, card_insert_of_notMem (fun h => he0 (mem_filter.1 h).1)] at this
      exact this
    have du := degE u (by rw [hends]; simp)
    have dv := degE v (by rw [hends]; simp)
    have mu : K - (Δ - 1) ≤ (M u).card := le_trans (by omega) (cardM u)
    have mv : K - (Δ - 1) ≤ (M v).card := le_trans (by omega) (cardM v)
    by_cases hcommon : ∃ k, k ∈ M u ∧ k ∈ M v
    · obtain ⟨k, hku, hkv⟩ := hcommon
      exact finish c hlt hp k ((memM _ _).1 hku).1 ((memM _ _).1 hku).2 ((memM _ _).1 hkv).2
    push Not at hcommon
    have dis : Disjoint (M u) (M v) := disjoint_left.2 hcommon
    have h1 : 0 < (M u).card := by omega
    obtain ⟨a, ha⟩ := card_pos.1 h1
    have haK := ((memM _ _).1 ha).1
    have hau := ((memM _ _).1 ha).2
    have hav : ¬Free ends E c v a := fun h => hcommon a ha ((memM _ _).2 ⟨haK, h⟩)
    obtain ⟨f, hf, hvf, hcf⟩ : ∃ f ∈ E, v ∈ ends f ∧ c f = a := by
      simp only [Free, not_forall, not_not] at hav
      obtain ⟨f, hf, hvf, hcf⟩ := hav
      exact ⟨f, hf, hvf, hcf⟩
    obtain ⟨w, hw⟩ : ∃ w, w ∈ (ends f).erase v := by
      apply card_pos.1
      rw [card_erase_of_mem hvf, h2E f hf]
      omega
    obtain ⟨hwv, hwf⟩ := mem_erase.1 hw
    have hwu : w ≠ u := fun h => hau f hf (h ▸ hwf) hcf
    have dw : (E.filter fun e => w ∈ ends e).card ≤ Δ :=
      le_trans (card_le_card (filter_subset_filter _ (subset_insert _ _))) (hΔ w)
    have mw : K - Δ ≤ (M w).card := le_trans (by omega) (cardM w)
    have hfends : ends f = {v, w} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [h2E f hf, card_pair hwv.symm]
    -- recolouring `f` with a colour free at `v` and `w` frees `a` at `v`
    have move : ∀ c : ι → ℕ, (∀ e ∈ E, c e < K) → Proper ends E c → c f = a →
        Free ends E c u a → ∀ k < K, Free ends E c v k → Free ends E c w k →
        ∃ c : ι → ℕ, (∀ e ∈ insert e0 E, c e < K) ∧ Proper ends (insert e0 E) c := by
      intro c hlt hp hcf hau k hk fv fw
      have hka : k ≠ a := fun h => fv f hf hvf (hcf.trans h.symm)
      have new : ∀ g ∈ E, g ≠ f → Function.update c f k g = c g := fun g _ h =>
        Function.update_of_ne h _ _
      have atf : ∀ x ∈ ends f, ∀ g ∈ E, x ∈ ends g → g ≠ f → c g ≠ k := by
        intro x hx g hg hxg _
        rw [hfends] at hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [fv g hg hxg, fw g hg hxg]
      refine finish (Function.update c f k) (fun e he => ?_) (fun e he g hg hne x hxe hxg => ?_)
        a haK (fun g hg hug => ?_) (fun g hg hvg => ?_)
      · by_cases h : e = f
        · rw [h, Function.update_self]; exact hk
        · rw [new e he h]; exact hlt e he
      · by_cases h : e = f
        · have hgf : g ≠ f := fun hg' => hne (h.trans hg'.symm)
          rw [h, Function.update_self, new g hg hgf]
          exact fun hh => atf x (h ▸ hxe) g hg hxg hgf hh.symm
        by_cases h' : g = f
        · rw [h', Function.update_self, new e he h]
          exact atf x (h' ▸ hxg) e he hxe h
        rw [new e he h, new g hg h']
        exact hp e he g hg hne x hxe hxg
      · by_cases h : g = f
        · rw [h, Function.update_self]; exact hka
        · rw [new g hg h]; exact hau g hg hug
      · by_cases h : g = f
        · rw [h, Function.update_self]; exact hka
        · rw [new g hg h]
          exact fun hh => hp g hg f hf h v hvg hvf (hh.trans hcf.symm)
    -- `w` has a free colour which is free at `u` or at `v`
    have meet : ∃ k, k ∈ M w ∧ (k ∈ M u ∨ k ∈ M v) := by
      by_contra h
      push Not at h
      have d : Disjoint (M w) (M u ∪ M v) := disjoint_left.2 fun k hk hk' => by
        rcases mem_union.1 hk' with h' | h'
        exacts [(h k hk).1 h', (h k hk).2 h']
      have sub : M w ∪ (M u ∪ M v) ⊆ range K := by
        intro k hk
        simp only [mem_union, memM] at hk
        rcases hk with h | h | h <;> exact mem_range.2 h.1
      have := card_le_card sub
      rw [card_union_of_disjoint d, card_union_of_disjoint dis, card_range] at this
      omega
    obtain ⟨g, hgw, hg⟩ := meet
    have hgK := ((memM _ _).1 hgw).1
    have hgfw := ((memM _ _).1 hgw).2
    rcases hg with hgu | hgv
    swap
    · exact move c hlt hp hcf hau g hgK ((memM _ _).1 hgv).2 hgfw
    have hgfu := ((memM _ _).1 hgu).2
    have h1 : 0 < (M v).card := by omega
    obtain ⟨b, hb⟩ := card_pos.1 h1
    have hbK := ((memM _ _).1 hb).1
    have hbv := ((memM _ _).1 hb).2
    have hgv : ¬Free ends E c v g := fun h => hcommon g hgu ((memM _ _).2 ⟨hgK, h⟩)
    have hga : g ≠ a := fun h => hgfw f hf hwf (hcf.trans h.symm)
    have hab : a ≠ b := fun h => hbv f hf hvf (hcf.trans h)
    have lt_of : ∀ c' : ι → ℕ, (∀ e ∈ E, c e ≠ g → c e ≠ b → c' e = c e) →
        (∀ e ∈ E, (c e = g ∨ c e = b) → c' e = c e ∨ c' e = g ∨ c' e = b) → ∀ e ∈ E, c' e < K := by
      intro c' s1 s2 e he
      by_cases h : c e = g ∨ c e = b
      · rcases s2 e he h with h' | h' | h' <;> rw [h']
        exacts [hlt e he, hgK, hbK]
      · push Not at h
        rw [s1 e he h.1 h.2]; exact hlt e he
    obtain ⟨c', hp', s1, s2, sout, sin, -⟩ := swap_exists E c h2E hp g b v
    have hSv : (kempe ends E c g b).Reachable v v := SimpleGraph.Reachable.refl v
    by_cases hSu : (kempe ends E c g b).Reachable v u
    swap
    · -- swap the chain of `v`
      refine finish c' (lt_of c' s1 s2) hp' g hgK (fun e he hue => ?_) (fun e he hve => ?_)
      · rw [sout u hSu e he hue]; exact hgfu e he hue
      · rw [sin v hSv e he hve]
        intro h
        have := congrArg (Equiv.swap g b) h
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact hbv e he hve this
    · -- `u` and `v` are on the same chain, so `w` is not; swap the chain of `w`
      obtain ⟨c'', hp'', t1, t2, tout, tin, three⟩ := swap_exists E c h2E hp g b w
      have nTv : ¬(kempe ends E c g b).Reachable w v := fun h =>
        three u v huv hwu.symm hwv.symm (h.trans hSu) h (Or.inl hgfu) (Or.inr hbv) (Or.inl hgfw)
      have nTu : ¬(kempe ends E c g b).Reachable w u := fun h => nTv (h.trans hSu.symm)
      refine move c'' (lt_of c'' t1 t2) hp'' ?_ (fun e he hue => ?_) b hbK (fun e he hve => ?_)
        (fun e he hwe => ?_)
      · rw [t1 f hf (by rw [hcf]; exact hga.symm) (by rw [hcf]; exact hab)]; exact hcf
      · rw [tout u nTu e he hue]; exact hau e he hue
      · rw [tout v nTv e he hve]; exact hbv e he hve
      · rw [tin w (SimpleGraph.Reachable.refl w) e he hwe]
        intro h
        have := congrArg (Equiv.swap g b) h
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        exact hgfw e he hwe this

end Shannon
