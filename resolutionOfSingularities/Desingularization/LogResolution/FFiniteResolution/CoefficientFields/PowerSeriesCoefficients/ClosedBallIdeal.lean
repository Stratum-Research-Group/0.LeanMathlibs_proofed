import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.FrobeniusApproximation
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebraMap
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

abbrev spanValuationLtOne (R : Subring Ω) : Ideal R := Ideal.span {x : R | w (x : Ω) < 1}

def closedBallIdeal (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) (b : ℝ≥0) : Ideal R where
  carrier := {x | w (x : Ω) ≤ b}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    show w ((x : Ω) + y) ≤ b
    exact (w.map_add _ _).trans (max_le hx hy)
  smul_mem' := by
    intro c x hx
    show w ((c : Ω) * x) ≤ b
    rw [map_mul]
    calc w (c : Ω) * w x ≤ 1 * b := mul_le_mul' (hw c) hx
      _ = b := one_mul b

theorem mem_closedBallIdeal {R : Subring Ω} {hw : ∀ x : R, w (x : Ω) ≤ 1} {b : ℝ≥0} {x : R} :
    x ∈ closedBallIdeal w R hw b ↔ w (x : Ω) ≤ b := Iff.rfl

private theorem pow_le_closedBallIdeal_pow (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) {J : Ideal R} {c : ℝ≥0}
    (hJ : J ≤ closedBallIdeal w R hw c) : ∀ n, J ^ n ≤ closedBallIdeal w R hw (c ^ n) := by
  intro n
  induction n with
  | zero => intro x _; rw [mem_closedBallIdeal, pow_zero]; exact hw x
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro a ha b hb
    rw [mem_closedBallIdeal]
    show w ((a : Ω) * b) ≤ c ^ (n + 1)
    rw [map_mul, pow_succ]
    exact mul_le_mul' (ih ha) (hJ hb)

theorem sub_mem_pow_of_succ_sub_mem_pow {R : Subring Ω} {r : ℕ → R} {I : Ideal R} (hr : ∀ N, r (N + 1) - r N ∈ I ^ N) (j : ℕ) :
    ∀ N, j ≤ N → r N - r j ∈ I ^ j := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hjN ih =>
    have e : r (N + 1) - r j = (r (N + 1) - r N) + (r N - r j) := by abel
    rw [e]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right hjN (hr N)) ih

theorem exists_valuation_sub_lt_and_prod_lt (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) {m : ℕ} (z : Fin m → R)
    (hz : spanValuationLtOne w R ≤ Ideal.span (Set.range z)) (hz' : ∀ k, w (z k : Ω) < 1)
    {g : Ω} (hg : g ≠ 0) (r : ℕ → R) (hr : ∀ N, r (N + 1) - r N ∈ spanValuationLtOne w R ^ N)
    (hlim : ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (g - r N) < ε) :
    ∃ j, w (g - r j) < w g ∧ ∀ f : Fin j → Fin m, w (∏ t, (z (f t) : Ω)) < w g := by
  set c : ℝ≥0 := Finset.univ.sup (fun k => w (z k : Ω)) with hc
  have hc1 : c < 1 := by
    rw [hc, Finset.sup_lt_iff (zero_lt_one)]
    intro k _; exact hz' k
  have hwg : 0 < w g := (Valuation.pos_iff w).2 hg
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hwg hc1
  have hzc : ∀ k, w (z k : Ω) ≤ c := fun k =>
    Finset.le_sup (f := fun k => w (z k : Ω)) (Finset.mem_univ k)
  have hball : spanValuationLtOne w R ≤ closedBallIdeal w R hw c := hz.trans (by
    rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩; exact hzc k)
  refine ⟨j, ?_, fun f => ?_⟩
  · obtain ⟨N₀, hN₀⟩ := hlim (w g) hwg
    have h1 := hN₀ (max N₀ j) (le_max_left _ _)
    have h2 : w ((r (max N₀ j) : Ω) - r j) ≤ c ^ j :=
      pow_le_closedBallIdeal_pow w R hw hball j (sub_mem_pow_of_succ_sub_mem_pow hr j _ (le_max_right _ _))
    have e : g - r j = (g - r (max N₀ j)) + ((r (max N₀ j) : Ω) - r j) := by ring
    rw [e]
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt h1 (lt_of_le_of_lt h2 hj))
  · rw [map_prod]
    calc ∏ t, w (z (f t) : Ω) ≤ ∏ _t : Fin j, c :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le) (fun t _ => hzc (f t))
      _ = c ^ j := by simp
      _ < w g := hj

theorem map_spanValuationLtOne_le {R₁ R₂ : Subring Ω} (h : R₁ ≤ R₂) :
    Ideal.map (Subring.inclusion h) (spanValuationLtOne w R₁) ≤ spanValuationLtOne w R₂ := by
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact Ideal.subset_span (show w ((Subring.inclusion h x : R₂) : Ω) < 1 from hx)

theorem map_pow_spanValuationLtOne_le {R₁ R₂ : Subring Ω} (h : R₁ ≤ R₂) (N : ℕ) :
    Ideal.map (Subring.inclusion h) (spanValuationLtOne w R₁ ^ N) ≤ spanValuationLtOne w R₂ ^ N := by
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono (map_spanValuationLtOne_le w h) N

theorem adicCompletion_mono {R₁ R₂ : Subring Ω} (h : R₁ ≤ R₂) : adicCompletion w R₁ ⊆ adicCompletion w R₂ := by
  rintro f ⟨r, hr, hlim⟩
  refine ⟨fun N => Subring.inclusion h (r N), fun N => ?_, hlim⟩
  rw [← map_sub]
  exact map_pow_spanValuationLtOne_le w h N (Ideal.mem_map_of_mem _ (hr N))

theorem inv_mem_adicCompletion {R : Subring Ω} (hunit : ∀ x : R, w (x : Ω) = 1 → (x : Ω)⁻¹ ∈ R)
    {f : Ω} (hf : f ∈ adicCompletion w R) (hf1 : w f = 1) : f⁻¹ ∈ adicCompletion w R := by
  obtain ⟨s, hs, hlim⟩ := hf
  obtain ⟨N₀, hN₀⟩ := hlim 1 one_pos
  have hs1 : ∀ N, N₀ ≤ N → w (s N : Ω) = 1 := by
    intro N hN
    have := hN₀ N hN
    rw [← hf1] at this ⊢
    exact Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact this)
  have hs0 : ∀ N, N₀ ≤ N → (s N : Ω) ≠ 0 := fun N hN h => by
    have := hs1 N hN; rw [h, map_zero] at this; exact zero_ne_one this
  have hf0 : f ≠ 0 := by intro h; rw [h, map_zero] at hf1; exact zero_ne_one hf1
  let t : ℕ → R := fun N => ⟨(s (N + N₀) : Ω)⁻¹, hunit _ (hs1 _ (by omega))⟩
  refine ⟨t, fun N => ?_, fun ε hε => ?_⟩
  · have a0 := hs0 (N + N₀) (by omega)
    have a1 := hs0 (N + 1 + N₀) (by omega)
    have hd : t (N + 1) - t N = (s (N + N₀) - s (N + 1 + N₀)) * t (N + 1) * t N := by
      apply Subtype.ext
      show (s (N + 1 + N₀) : Ω)⁻¹ - (s (N + N₀) : Ω)⁻¹ =
        ((s (N + N₀) : Ω) - s (N + 1 + N₀)) * (s (N + 1 + N₀) : Ω)⁻¹ * (s (N + N₀) : Ω)⁻¹
      field_simp
    rw [hd]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ?_)
    have := hs (N + N₀)
    have e : N + 1 + N₀ = N + N₀ + 1 := by omega
    rw [e, ← neg_sub]
    exact neg_mem (Ideal.pow_le_pow_right (by omega) this)
  · obtain ⟨N₁, hN₁⟩ := hlim ε hε
    refine ⟨N₁, fun N hN => ?_⟩
    show w (f⁻¹ - (s (N + N₀) : Ω)⁻¹) < ε
    have a0 := hs0 (N + N₀) (by omega)
    rw [inv_sub_inv hf0 a0, map_div₀, map_mul, hf1, hs1 _ (by omega), one_mul, div_one,
      Valuation.map_sub_swap]
    exact hN₁ _ (by omega)

theorem div_mem_adicCompletion_and_valuation_eq_one {R₁ R₂ : Subring Ω} (hle : R₁ ≤ R₂) {m : ℕ} (z : Fin m → R₁)
    (hz : spanValuationLtOne w R₁ ≤ Ideal.span (Set.range z))
    {g : Ω} (r : ℕ → R₁) (hr : ∀ N, r (N + 1) - r N ∈ spanValuationLtOne w R₁ ^ N)
    (hlim : ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (g - r N) < ε)
    (j : ℕ) (hgj : w (g - r j) < w g) {X : Ω} (hX : X ≠ 0)
    (hu : (r j : Ω) / X ∈ R₂) (hu1 : w ((r j : Ω) / X) = 1)
    (hprod : ∀ f : Fin j → Fin m, (∏ t, (z (f t) : Ω)) / r j ∈ R₂) :
    g / X ∈ adicCompletion w R₂ ∧ w (g / X) = 1 := by
  have hrj0 : (r j : Ω) ≠ 0 := by
    intro h0; rw [h0, zero_div, map_zero] at hu1; exact zero_ne_one hu1
  set φ := Subring.inclusion hle with hφ
  set g2 : R₂ := φ (r j) with hg2
  have hkey : Ideal.map φ (spanValuationLtOne w R₁ ^ j) ≤ Ideal.span {g2} := by
    rw [Ideal.map_pow]
    refine (Ideal.pow_right_mono (Ideal.map_mono hz) j).trans ?_
    rw [Ideal.map_span, ← Set.range_comp]
    rw [Ideal.span, Submodule.span_pow, ← Ideal.span, Ideal.span_le]
    intro a ha
    obtain ⟨f, rfl⟩ := Set.mem_pow.1 ha
    rw [List.prod_ofFn]
    choose idx hidx using fun t => (f t).2
    rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    refine ⟨⟨(∏ t, (z (idx t) : Ω)) / r j, hprod idx⟩, ?_⟩
    apply Subtype.ext
    have hf : ∀ t, (((f t : R₂)) : Ω) = (z (idx t) : Ω) := fun t => by rw [← hidx t]; rfl
    show (∏ t, (z (idx t) : Ω)) / r j * r j = ((∏ t, (f t : R₂) : R₂) : Ω)
    rw [div_mul_cancel₀ _ hrj0, SubmonoidClass.coe_finsetProd]
    exact Finset.prod_congr rfl fun t _ => (hf t).symm
  have hq : ∀ N (y : R₁), y ∈ spanValuationLtOne w R₁ ^ (N + j) → ∃ t : R₂, t ∈ spanValuationLtOne w R₂ ^ N ∧ (t : Ω) = y / r j := by
    intro N y hy
    have h1 : φ y ∈ Ideal.map φ (spanValuationLtOne w R₁ ^ N * spanValuationLtOne w R₁ ^ j) :=
      Ideal.mem_map_of_mem φ (by rwa [← pow_add])
    rw [Ideal.map_mul] at h1
    have h2 : φ y ∈ spanValuationLtOne w R₂ ^ N * Ideal.span {g2} :=
      Ideal.mul_mono (map_pow_spanValuationLtOne_le w hle N) hkey h1
    obtain ⟨t, ht, hty⟩ := Ideal.mem_mul_span_singleton.1 h2
    refine ⟨t, ht, ?_⟩
    have : (t : Ω) * r j = y := congrArg Subtype.val hty
    rw [← this, mul_div_cancel_right₀ _ hrj0]
  have hmem : ∀ N, (r (N + j) : Ω) / X ∈ R₂ := by
    intro N
    obtain ⟨t, -, ht⟩ := hq 0 (r (N + j) - r j)
      (by rw [zero_add]; exact sub_mem_pow_of_succ_sub_mem_pow hr j (N + j) (Nat.le_add_left j N))
    have e : (r (N + j) : Ω) / X = (t : Ω) * ((r j : Ω) / X) + (r j : Ω) / X := by
      rw [ht]; push_cast; field_simp; ring
    rw [e]; exact R₂.add_mem (R₂.mul_mem t.2 hu) hu
  have hX' : 0 < w X := (Valuation.pos_iff w).2 hX
  refine ⟨⟨fun N => ⟨(r (N + j) : Ω) / X, hmem N⟩, fun N => ?_, fun ε hε => ?_⟩, ?_⟩
  · obtain ⟨t, ht, htv⟩ := hq N _ (hr (N + j))
    have hd : (⟨(r (N + 1 + j) : Ω) / X, hmem (N + 1)⟩ : R₂) - ⟨(r (N + j) : Ω) / X, hmem N⟩ =
        t * ⟨(r j : Ω) / X, hu⟩ := by
      apply Subtype.ext
      have e : N + 1 + j = N + j + 1 := by omega
      show (r (N + 1 + j) : Ω) / X - (r (N + j) : Ω) / X = (t : Ω) * ((r j : Ω) / X)
      rw [e, htv]; push_cast; field_simp
    show (⟨(r (N + 1 + j) : Ω) / X, hmem (N + 1)⟩ : R₂) - ⟨(r (N + j) : Ω) / X, hmem N⟩ ∈ spanValuationLtOne w R₂ ^ N
    rw [hd]; exact Ideal.mul_mem_right _ _ ht
  · obtain ⟨N₀, hN₀⟩ := hlim (ε * w X) (mul_pos hε hX')
    refine ⟨N₀, fun N hN => ?_⟩
    show w (g / X - (r (N + j) : Ω) / X) < ε
    rw [← sub_div, map_div₀]
    exact (div_lt_iff₀ hX').2 (hN₀ (N + j) (by omega))
  · have h1 : w (r j : Ω) = w g :=
      Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact hgj)
    rw [map_div₀, ← h1, ← map_div₀, hu1]

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} {l : IntermediateField κ Ω}

theorem restrict_apply (f : l) : Desingularization.restrict w l f = w (f : Ω) := rfl

theorem inv_mem_of_valuation_eq_one {R : Subalgebra κ l} [IsLocalRing R]
    (hdom : ∀ x : R, x ∈ IsLocalRing.maximalIdeal R ↔ Desingularization.restrict w l (x : l) < 1)
    {f : l} (hf : f ∈ R) (h1 : Desingularization.restrict w l f = 1) : f⁻¹ ∈ R := by
  have hy : (⟨f, hf⟩ : R) ∉ IsLocalRing.maximalIdeal R := by
    rw [hdom]; show ¬ (Desingularization.restrict w l f < 1); rw [h1]; exact lt_irrefl 1
  obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.1 hy
  have hm : f * (((u⁻¹ : Rˣ) : R) : l) = 1 := by
    have := congrArg (fun x : R => (x : l)) u.mul_inv
    simpa [hu] using this
  rw [← eq_inv_of_mul_eq_one_right hm]
  exact ((u⁻¹ : Rˣ) : R).2

theorem inv_mem_map_toSubring_of_valuation_eq_one {R : Subalgebra κ l} [IsLocalRing R]
    (hdom : ∀ x : R, x ∈ IsLocalRing.maximalIdeal R ↔ Desingularization.restrict w l (x : l) < 1) :
    ∀ x : (R.map l.val).toSubring, w (x : Ω) = 1 → (x : Ω)⁻¹ ∈ (R.map l.val).toSubring := by
  intro x hx
  obtain ⟨f, hf, hfx⟩ := Subalgebra.mem_map.1 x.2
  have h1 : Desingularization.restrict w l f = 1 := by rw [restrict_apply]; rw [← hx, ← hfx]; rfl
  rw [Subalgebra.mem_toSubring, Subalgebra.mem_map]
  refine ⟨f⁻¹, inv_mem_of_valuation_eq_one w hdom hf h1, ?_⟩
  rw [← hfx]; simp

theorem map_toSubring_mono {S R : Subalgebra κ l} (h : S ≤ R) :
    (S.map l.val).toSubring ≤ (R.map l.val).toSubring := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx
  exact Subalgebra.mem_map.2 ⟨f, h hf, rfl⟩

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.LocalUniformizationCharts.CenterSubalgebraMonomials in
theorem exists_refinement_monomial_completion (p : ℕ) [Fact p.Prime] : ExistsRefinementMonomialCompletion.{u} p := by
  classical
  intro Ω _ _ w _ κ l _ _ _ hMonomialChartUniformization B S x hS hBfg hBS hDen a g hg
  obtain ⟨⟨c, y, hreg⟩, hval, -⟩ := id hS
  obtain ⟨hRL, -, hfrac, hwS, hdomS, hspan, -⟩ := hreg
  set z : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + c) → S := Fin.append x y with hzdef
  set R₁ := (S.map l.val).toSubring with hR₁
  have hw1 : ∀ x0 : R₁, w (x0 : Ω) ≤ 1 := by
    intro x0
    obtain ⟨f, hf, hfx⟩ := Subalgebra.mem_map.1 x0.2
    rw [← hfx]; exact hwS ⟨f, hf⟩
  let z₁ : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + c) → R₁ := fun k =>
    ⟨((z k : l) : Ω), Subalgebra.mem_map.2 ⟨(z k : l), (z k).2, rfl⟩⟩
  let ψ : S →+* R₁ :=
    { toFun := fun s => ⟨((s : l) : Ω), Subalgebra.mem_map.2 ⟨(s : l), s.2, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hz : ClosedBallIdeal.spanValuationLtOne w R₁ ≤ Ideal.span (Set.range z₁) := by
    rw [Ideal.span_le]
    intro x0 hx0
    obtain ⟨f, hf, hfx⟩ := Subalgebra.mem_map.1 x0.2
    have hs : (⟨f, hf⟩ : S) ∈ IsLocalRing.maximalIdeal S := by
      rw [hdomS]; show w (f : Ω) < 1; rw [show (f : Ω) = x0 from hfx]; exact hx0
    rw [← hspan] at hs
    have h2 := Ideal.mem_map_of_mem ψ hs
    rw [Ideal.map_span, ← Set.range_comp] at h2
    have e : ψ ⟨f, hf⟩ = x0 := Subtype.ext hfx
    rw [e] at h2
    exact h2
  have hz' : ∀ k, w (z₁ k : Ω) < 1 := fun k => by
    have : z k ∈ IsLocalRing.maximalIdeal S := by rw [← hspan]; exact Ideal.subset_span ⟨k, rfl⟩
    exact (hdomS _).1 this
  choose r hr hlim using fun i => (hg i).2
  choose j hj1 hj2 using fun i => ClosedBallIdeal.exists_valuation_sub_lt_and_prod_lt w R₁ hw1 z₁ hz hz' (hg i).1 (r i) (hr i) (hlim i)
  choose gl hgl hglv using fun i => Subalgebra.mem_map.1 (r i (j i)).2
  have hglv' : ∀ i, ((gl i : l) : Ω) = (r i (j i) : Ω) := hglv
  have hwg : ∀ i, w (gl i : Ω) = w (g i) := fun i => by
    rw [hglv' i]; exact Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact hj1 i)
  have hgl0 : ∀ i, gl i ≠ 0 := fun i h => by
    have : w (g i) = 0 := by rw [← hwg i, h]; simp
    exact (hg i).1 ((Valuation.zero_iff w).1 this)
  let q : ∀ i, (Fin (j i) → Fin (Desingularization.rationalRank (Desingularization.restrict w l) + c)) → l := fun i f =>
    (∏ t, ((z (f t) : S) : l)) / gl i
  obtain ⟨s0, b0, hs0, hb0, hb0m, hB'1, hB'2⟩ := hDen
  set B' := B ⊔ Algebra.adjoin κ ((fun a => a / b0) '' (s0 : Set l)) with hB'
  have hb0ne : b0 ≠ 0 := by
    obtain ⟨u, a0, hu⟩ := hb0m
    rw [hu]
    exact mul_ne_zero (u.isUnit.map S.val).ne_zero
      (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hval.1 i))
  let P : Subalgebra κ l :=
    { carrier := {f | ∃ N : ℕ, f * b0 ^ N ∈ B}
      mul_mem' := by
        rintro f1 f2 ⟨N, hN⟩ ⟨M, hM⟩
        refine ⟨N + M, ?_⟩
        have e : f1 * f2 * b0 ^ (N + M) = (f1 * b0 ^ N) * (f2 * b0 ^ M) := by ring
        rw [e]; exact B.mul_mem hN hM
      add_mem' := by
        rintro f1 f2 ⟨N, hN⟩ ⟨M, hM⟩
        refine ⟨N + M, ?_⟩
        have e : (f1 + f2) * b0 ^ (N + M) = f1 * b0 ^ N * b0 ^ M + f2 * b0 ^ M * b0 ^ N := by ring
        rw [e]
        exact B.add_mem (B.mul_mem hN (B.pow_mem hb0 M)) (B.mul_mem hM (B.pow_mem hb0 N))
      algebraMap_mem' := fun c0 => ⟨0, by simpa using B.algebraMap_mem c0⟩ }
  have hB'P : B' ≤ P := sup_le (fun f hf => ⟨0, by simpa using hf⟩) (Algebra.adjoin_le (by
    rintro _ ⟨a1, ha1, rfl⟩
    exact ⟨1, by rw [pow_one, div_mul_cancel₀ _ hb0ne]; exact hs0 a1 ha1⟩))
  have hBfrac : IsFractionRing B l := by
    apply isFractionRing_of_forall_eq_div
    intro f
    obtain ⟨a', b', hb', hab⟩ := IsFractionRing.div_surjective (A := S) f
    obtain ⟨ga, hga, ha, hha, hva, hae⟩ := (hB'2 (a' : l)).1 a'.2
    obtain ⟨gb, hgb, hb, hhb, hvb, hbe⟩ := (hB'2 (b' : l)).1 b'.2
    have hb'0 : (b' : l) ≠ 0 := fun h => nonZeroDivisors.ne_zero hb' (Subtype.ext h)
    have ha0 : ha ≠ 0 := fun h => by rw [h, map_zero] at hva; exact zero_ne_one hva
    have hb0' : hb ≠ 0 := fun h => by rw [h, map_zero] at hvb; exact zero_ne_one hvb
    have gb0 : gb ≠ 0 := fun h => hb'0 (by rw [hbe, h, zero_div])
    obtain ⟨N1, hN1⟩ := hB'P (B'.mul_mem hga hhb)
    obtain ⟨N2, hN2⟩ := hB'P (B'.mul_mem hha hgb)
    refine ⟨ga * hb * b0 ^ N1 * b0 ^ N2, B.mul_mem hN1 (B.pow_mem hb0 _),
      ha * gb * b0 ^ N2 * b0 ^ N1, B.mul_mem hN2 (B.pow_mem hb0 _),
      mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 gb0) (pow_ne_zero _ hb0ne)) (pow_ne_zero _ hb0ne), ?_⟩
    rw [← hab]
    show (a' : l) / (b' : l) = _
    rw [hae, hbe]
    field_simp
  let Ψ : Finset l := ((Finset.univ.image gl ∪
      Finset.univ.biUnion fun i => Finset.univ.image (q i)) ∪ s0.image (fun a => a / b0)).erase 0
  obtain ⟨R, x', hRc, hBR, hDenR, hmono⟩ :=
    hMonomialChartUniformization B hBfg hBfrac (fun f hf => hwS ⟨f, hBS hf⟩) Ψ (Finset.notMem_erase 0 _)
  obtain ⟨⟨c', y', hreg'⟩, -, -⟩ := id hRc
  obtain ⟨hRL', -, -, hwR, hdomR, -, -⟩ := hreg'
  have hΨ : ∀ q0 : l, q0 ≠ 0 → q0 ∈ (Finset.univ.image gl ∪
      Finset.univ.biUnion fun i => Finset.univ.image (q i)) ∪ s0.image (fun a => a / b0) →
      Desingularization.restrict w l q0 ≤ 1 → q0 ∈ R :=
    fun q0 h0 hq hv => (hmono q0 (Finset.mem_erase.2 ⟨h0, hq⟩)).2 hv
  have hB'R : B' ≤ R := sup_le hBR (Algebra.adjoin_le (by
    rintro _ ⟨a1, ha1, rfl⟩
    by_cases h0 : a1 / b0 = 0
    · show a1 / b0 ∈ R
      rw [h0]; exact R.zero_mem
    · exact hΨ _ h0 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha1))
        (hB'1 _ (le_sup_right (a := B) (Algebra.subset_adjoin ⟨a1, ha1, rfl⟩)))))
  have hSR : S ≤ R := by
    intro f hf
    obtain ⟨g1, hg1, h1, hh1, hv1, rfl⟩ := (hB'2 f).1 hf
    rw [div_eq_mul_inv]
    exact R.mul_mem (hB'R hg1) (ClosedBallIdeal.inv_mem_of_valuation_eq_one w hdomR (hB'R hh1) hv1)
  refine ⟨R, x', hRc, hSR, hDenR, fun i => ?_⟩
  have hle := ClosedBallIdeal.map_toSubring_mono hSR
  obtain ⟨e, he, he1, a1, hea⟩ := exists_eq_mul_prod_of_isUnitTimesMonomial hwR ((hmono (gl i) (Finset.mem_erase.2 ⟨hgl0 i,
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩)).1)
  have hX : (∏ t, ((x' t : l) : Ω) ^ a1 t) ≠ 0 := fun h => hgl0 i (Subtype.ext (by rw [hea, h, mul_zero]; rfl))
  have hre : (r i (j i) : Ω) / (∏ t, ((x' t : l) : Ω) ^ a1 t) = e := by
    rw [← hglv' i, hea, mul_div_cancel_right₀ _ hX]
  have hwr : 0 < w (r i (j i) : Ω) := by
    rw [← hglv' i, hwg i]; exact (Valuation.pos_iff w).2 (hg i).1
  have hprod : ∀ f : Fin (j i) → Fin (Desingularization.rationalRank (Desingularization.restrict w l) + c),
      (∏ t, (z₁ (f t) : Ω)) / (r i (j i) : Ω) ∈ (R.map l.val).toSubring := by
    intro f
    have hqc : ((q i f : l) : Ω) = (∏ t, (z₁ (f t) : Ω)) / (r i (j i) : Ω) := by
      rw [← hglv' i]; simp only [q]; push_cast; rfl
    rw [← hqc]
    by_cases hq0 : q i f = 0
    · rw [hq0]; exact Subalgebra.mem_map.2 ⟨0, R.zero_mem, map_zero _⟩
    · have hv : Desingularization.restrict w l (q i f) ≤ 1 := by
        rw [ClosedBallIdeal.restrict_apply, hqc, map_div₀, div_le_one₀ hwr]
        rw [← hglv' i, hwg i]; exact le_of_lt (hj2 i f)
      refine Subalgebra.mem_map.2 ⟨q i f, hΨ _ hq0 (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ f)⟩))) hv, rfl⟩
  have hc := ClosedBallIdeal.div_mem_adicCompletion_and_valuation_eq_one w hle z₁ hz (r i) (hr i) (hlim i) (j i) (hj1 i) hX (by rw [hre]; exact he)
    (by rw [hre]; exact he1) hprod
  refine ⟨g i / ∏ t, ((x' t : l) : Ω) ^ a1 t, hc.1, ?_,
    ClosedBallIdeal.inv_mem_adicCompletion w (ClosedBallIdeal.inv_mem_map_toSubring_of_valuation_eq_one w hdomR) hc.1 hc.2, a1, ?_⟩
  · intro h; have := hc.2; rw [h, map_zero] at this; exact zero_ne_one this
  · rw [div_mul_cancel₀ _ hX]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
