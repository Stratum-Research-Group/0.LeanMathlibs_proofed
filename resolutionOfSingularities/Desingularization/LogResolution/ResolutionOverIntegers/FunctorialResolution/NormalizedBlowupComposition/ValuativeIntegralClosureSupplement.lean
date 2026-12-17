import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CenteredPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.DominatingDvr
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosure
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosureSupplement
open NNReal

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal {R : Type u} [CommRing R] (I : Ideal R) (f : R) : Prop :=
  ∃ (n : ℕ) (c : ℕ → R), 0 < n ∧ (∀ i, c i ∈ I ^ i) ∧
    f ^ n + ∑ i ∈ Finset.range n, c (n - i) * f ^ i = 0

section
variable {D : Type u} [CommRing D] [IsDomain D]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_mem_span_algebraMap_eq (S : Set D) (y : FractionRing D)
    (hy : y ∈ Submodule.span (⊥ : Subalgebra D (FractionRing D))
      (algebraMap D (FractionRing D) '' S)) :
    ∃ d ∈ Ideal.span S, algebraMap D (FractionRing D) d = y := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨s, Ideal.subset_span hs, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, Submodule.add_mem _ ha hb, map_add _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨e, he⟩ := Algebra.mem_bot.1 r.2
    refine ⟨e * a, Ideal.mul_mem_left _ e ha, ?_⟩
    show algebraMap D (FractionRing D) (e * a) =
      (r : FractionRing D) * algebraMap D (FractionRing D) a
    rw [map_mul, he]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_mem_span_pow_algebraMap_eq (S : Set D) (i : ℕ) (y : FractionRing D)
    (hy : y ∈ Submodule.span (⊥ : Subalgebra D (FractionRing D))
      (algebraMap D (FractionRing D) '' S) ^ i) :
    ∃ d ∈ Ideal.span S ^ i, algebraMap D (FractionRing D) d = y := by
  induction i generalizing y with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hy
    obtain ⟨r, rfl⟩ := hy
    obtain ⟨e, he⟩ := Algebra.mem_bot.1 r.2
    exact ⟨e, by simp, he⟩
  | succ i ih =>
    rw [pow_succ] at hy
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨d, hd, rfl⟩ := ih a ha
      obtain ⟨e, he, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_mem_span_algebraMap_eq S b hb
      exact ⟨d * e, by rw [pow_succ]; exact Ideal.mul_mem_mul hd he, map_mul _ _ _⟩
    | add x _ y _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, Submodule.add_mem _ ha hb, map_add _ _ _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralOverIdeal_of_mem_idealIntegralClosure (S : Set D) (f : D)
    (h : algebraMap D (FractionRing D) f ∈
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure (⊥ : Subalgebra D (FractionRing D)) (algebraMap D (FractionRing D) '' S)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal (Ideal.span S) f := by
  obtain ⟨n, c, hn, hc, heq⟩ := h
  choose d hd hdc using fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_mem_span_pow_algebraMap_eq S i (c i) (hc i)
  refine ⟨n, d, hn, hd, IsFractionRing.injective D (FractionRing D) ?_⟩
  rw [map_zero, ← heq, map_add, map_sum, map_pow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, hdc]

end

section
variable {D : Type u} [CommRing D] [IsDomain D] [IsNoetherianRing D]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_valuation_of_not_isIntegralOverIdeal (I : Ideal D) (f : D) (hf : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal I f) :
    ∃ w : Valuation (FractionRing D) ℝ≥0,
      (∀ d : D, w (algebraMap D (FractionRing D) d) ≤ 1) ∧ (∀ x, w x = 0 → x = 0) ∧
      ∃ c : ℝ≥0, c < w (algebraMap D (FractionRing D) f) ∧
        ∀ a ∈ I, w (algebraMap D (FractionRing D) a) ≤ c := by
  classical
  have : FaithfulSMul D (FractionRing D) :=
    (faithfulSMul_iff_algebraMap_injective D (FractionRing D)).2
      (IsFractionRing.injective D (FractionRing D))
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian I : I.FG)
  set fK := algebraMap D (FractionRing D) f with hfK_def
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf ⟨1, fun _ => 0, one_pos, fun _ => Submodule.zero_mem _, by simp⟩
  have hfK : fK ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective D (FractionRing D))).2 hf0
  suffices H : ∃ w : Valuation (FractionRing D) ℝ≥0,
      (∀ d : D, w (algebraMap D (FractionRing D) d) ≤ 1) ∧ (∀ x, w x = 0 → x = 0) ∧
      ∀ g ∈ G, w (algebraMap D (FractionRing D) g) < w fK by
    obtain ⟨w, h1, h0, hlt⟩ := H
    have hpos : 0 < w fK := by
      rcases eq_or_ne (w fK) 0 with h | h
      · exact absurd (h0 _ h) hfK
      · exact pos_iff_ne_zero.2 h
    refine ⟨w, h1, h0, G.sup (fun g => w (algebraMap D (FractionRing D) g)), ?_, ?_⟩
    · exact (Finset.sup_lt_iff (by simpa using hpos)).2 hlt
    · intro a ha
      rw [← hG] at ha
      induction ha using Submodule.span_induction with
      | mem x hx => exact Finset.le_sup (f := fun g => w (algebraMap D (FractionRing D) g)) hx
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact (w.map_add _ _).trans (max_le hx hy)
      | smul r x _ hx =>
        rw [smul_eq_mul, map_mul, map_mul]
        exact (mul_le_of_le_one_left bot_le (h1 r)).trans hx
  by_cases hT : ∃ g ∈ G, g ≠ 0
  swap
  · push Not at hT
    refine ⟨1, fun d => Valuation.one_apply_le_one _, fun x hx => Valuation.one_apply_eq_zero_iff.1 hx,
      fun g hg => ?_⟩
    rw [hT g hg, map_zero, map_zero, Valuation.one_apply_of_ne_zero hfK]
    exact zero_lt_one
  obtain ⟨g₁, hg₁, hg₁0⟩ := hT
  set R : Subalgebra D (FractionRing D) := ⊥
  set IK : Set (FractionRing D) := algebraMap D (FractionRing D) '' (G : Set D)
  have hnot : fK ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R IK := fun h => hf (hG ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralOverIdeal_of_mem_idealIntegralClosure (G : Set D) f h)
  have hu : ∀ e ∈ Submodule.span R (∅ : Set (FractionRing D)), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (1 - e) := by
    intro e he
    rw [Submodule.span_empty, Submodule.mem_bot] at he
    subst he
    rw [sub_zero]
    exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  have hJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties.spanQuotientsUnion_ne_top_of_not_mem (R := R) (I := IK) (f := fK) (N := ∅) (Set.empty_subset _) hu hnot
  set CC := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties.adjoinQuotients R IK fK
  have hCfg : Algebra.adjoin D ((G.image fun g => algebraMap D (FractionRing D) g / fK :
      Finset (FractionRing D)) : Set (FractionRing D)) = CC := by
    apply le_antisymm
    · refine Algebra.adjoin_le fun x hx => ?_
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨g, hg, rfl⟩ := hx
      exact Algebra.subset_adjoin (Or.inr ⟨algebraMap D (FractionRing D) g, ⟨g, hg, rfl⟩, rfl⟩)
    · refine Algebra.adjoin_le fun x hx => ?_
      rcases hx with hx | ⟨y, ⟨g, hg, rfl⟩, rfl⟩
      · obtain ⟨e, rfl⟩ := Algebra.mem_bot.1 hx
        exact Subalgebra.algebraMap_mem _ e
      · exact Algebra.subset_adjoin
          (by simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]; exact ⟨g, hg, rfl⟩)
  have : Algebra.FiniteType D CC := by
    rw [← Subalgebra.fg_iff_finiteType, ← hCfg]; exact Subalgebra.fg_adjoin_finset _
  haveI hCN : IsNoetherianRing CC := Algebra.FiniteType.isNoetherianRing D CC
  have : IsNoetherianRing CC.toSubring := hCN
  have hFr : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion.IsFractionFieldOf CC.toSubring := by
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) z
    have hb0 : algebraMap D (FractionRing D) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    exact ⟨algebraMap D (FractionRing D) a, CC.algebraMap_mem a,
      algebraMap D (FractionRing D) b, CC.algebraMap_mem b, hb0, mul_div_cancel₀ _ hb0⟩
  obtain ⟨V₀, hCV, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring (A := CC.toSubring)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties.spanQuotientsUnion R IK fK ∅) hJ
  set T : Finset (FractionRing D) :=
    (G.filter (· ≠ 0)).image fun g => algebraMap D (FractionRing D) g / fK
  have hTC : ∀ g ∈ G, algebraMap D (FractionRing D) g / fK ∈ CC := fun g hg =>
    Algebra.subset_adjoin (Or.inr ⟨algebraMap D (FractionRing D) g, ⟨g, hg, rfl⟩, rfl⟩)
  have hT : ∀ t ∈ T, V₀.valuation t < 1 := by
    intro t ht
    simp only [T, Finset.mem_image, Finset.mem_filter] at ht
    obtain ⟨g, ⟨hg, -⟩, rfl⟩ := ht
    have hmem : (⟨_, hTC g hg⟩ : CC) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties.spanQuotientsUnion R IK fK ∅ :=
      Ideal.subset_span (Or.inl ⟨algebraMap D (FractionRing D) g, ⟨g, hg, rfl⟩, rfl⟩)
    exact (ValuationSubring.mem_nonunits_iff _).1 (hsub ⟨_, hmem, rfl⟩)
  have ht₁ : algebraMap D (FractionRing D) g₁ / fK ∈ T :=
    Finset.mem_image.2 ⟨g₁, Finset.mem_filter.2 ⟨hg₁, hg₁0⟩, rfl⟩
  have ht₁0 : algebraMap D (FractionRing D) g₁ / fK ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective D (FractionRing D))).2 hg₁0) hfK
  obtain ⟨V, hVd, hCV', hVT⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion.exists_dvr_valuation_lt_one_of_finset CC.toSubring hFr V₀ hCV T hT _ ht₁ ht₁0
  have := hVd
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V, fun d => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation_le_one_iff V _).2 (hCV' (CC.algebraMap_mem d)),
    fun x hx => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V).zero_iff.1 hx, fun g hg => ?_⟩
  by_cases hg0 : g = 0
  · rw [hg0, map_zero, map_zero]
    exact pos_iff_ne_zero.2 fun h => hfK ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V).zero_iff.1 h)
  · have hgK : algebraMap D (FractionRing D) g ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective D (FractionRing D))).2 hg0
    have hlt := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation_lt_one V (div_ne_zero hgK hfK)
      (hVT _ (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, hg0⟩, rfl⟩))
    have hpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V fK := pos_iff_ne_zero.2 fun h => hfK ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V).zero_iff.1 h)
    rw [map_div₀] at hlt
    exact (div_lt_one hpos).1 hlt

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosureSupplement
