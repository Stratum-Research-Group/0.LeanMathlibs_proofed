import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IntegralEquations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.DominatingDvr
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosureSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationsOnDomains
open NNReal

universe u

section

section
variable {D : Type u} [CommRing D] [IsDomain D] [IsNoetherianRing D] [IsLocalRing D]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuation_lt_one_of_mem_span (w : Valuation (FractionRing D) ℝ≥0)
    (h1 : ∀ d : D, w (algebraMap D (FractionRing D) d) ≤ 1) (Gm : Finset D)
    (hGm : ∀ g ∈ Gm, w (algebraMap D (FractionRing D) g) < 1) (d : D) (hd : d ∈ Ideal.span (Gm : Set D)) :
    w (algebraMap D (FractionRing D) d) < 1 := by
  classical
  have key : w (algebraMap D (FractionRing D) d) ≤ Gm.sup (fun g => w (algebraMap D (FractionRing D) g)) := by
    induction hd using Submodule.span_induction with
    | mem x hx => exact Finset.le_sup (f := fun g => w (algebraMap D (FractionRing D) g)) hx
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact (w.map_add _ _).trans (max_le hx hy)
    | smul r x _ hx =>
      rw [smul_eq_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_left bot_le (h1 r)).trans hx
  refine lt_of_le_of_lt key ?_
  rcases Finset.eq_empty_or_nonempty Gm with h | h
  · simp [h]
  · exact (Finset.sup_lt_iff (by simp)).2 hGm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuation_eq_one_of_isUnit (w : Valuation (FractionRing D) ℝ≥0)
    (h1 : ∀ d : D, w (algebraMap D (FractionRing D) d) ≤ 1) {d : D} (hd : IsUnit d) :
    w (algebraMap D (FractionRing D) d) = 1 := by
  obtain ⟨u, rfl⟩ := hd
  have e : w (algebraMap D (FractionRing D) u) * w (algebraMap D (FractionRing D) (u⁻¹ : Dˣ)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  refine le_antisymm (h1 _) ?_
  by_contra hc
  rw [not_le] at hc
  have := mul_lt_one_of_nonneg_of_lt_one_left
    (b := w (algebraMap D (FractionRing D) ((u⁻¹ : Dˣ) : D))) bot_le hc (h1 _)
  rw [e] at this
  exact lt_irrefl _ this

end

section
variable {D : Type u} [CommRing D] [IsDomain D] [IsNoetherianRing D] [IsLocalRing D]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.exists_valuation_of_not_isIntegralOverIdeal (I : Ideal D) (f : D) (hf : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal I f) :
    ∃ w : Valuation (FractionRing D) ℝ≥0, (∀ d : D, w (algebraMap D (FractionRing D) d) ≤ 1) ∧
      (∀ d : D, w (algebraMap D (FractionRing D) d) < 1 ↔ d ∈ IsLocalRing.maximalIdeal D) ∧
      (∀ x, w x = 0 → x = 0) ∧
      ∃ c : ℝ≥0, c < w (algebraMap D (FractionRing D) f) ∧ ∀ a ∈ I, w (algebraMap D (FractionRing D) a) ≤ c := by
  classical
  have : FaithfulSMul D (FractionRing D) :=
    (faithfulSMul_iff_algebraMap_injective D (FractionRing D)).2 (IsFractionRing.injective D (FractionRing D))
  have hinj := IsFractionRing.injective D (FractionRing D)
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian I : I.FG)
  obtain ⟨Gm, hGm⟩ := (IsNoetherian.noetherian (IsLocalRing.maximalIdeal D) : (IsLocalRing.maximalIdeal D).FG)
  have hGm' : Ideal.span (Gm : Set D) = IsLocalRing.maximalIdeal D := hGm
  set fK := algebraMap D (FractionRing D) f with hfK_def
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf ⟨1, fun _ => 0, one_pos, fun _ => Submodule.zero_mem _, by simp⟩
  have hfK : fK ≠ 0 := (map_ne_zero_iff _ hinj).2 hf0
  suffices H : ∃ w : Valuation (FractionRing D) ℝ≥0, (∀ d : D, w (algebraMap D (FractionRing D) d) ≤ 1) ∧
      (∀ x, w x = 0 → x = 0) ∧
      (∀ g ∈ Gm, w (algebraMap D (FractionRing D) g) < 1) ∧ ∀ g ∈ G, w (algebraMap D (FractionRing D) g) < w fK by
    obtain ⟨w, h1, h0, hm, hlt⟩ := H
    have hpos : 0 < w fK := by
      rcases eq_or_ne (w fK) 0 with h | h
      · exact absurd (h0 _ h) hfK
      · exact pos_iff_ne_zero.2 h
    refine ⟨w, h1, fun d => ⟨fun h => ?_, fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuation_lt_one_of_mem_span w h1 Gm hm d (hGm' ▸ h)⟩, h0,
      G.sup (fun g => w (algebraMap D (FractionRing D) g)), ?_, ?_⟩
    · by_contra hd
      exact (ne_of_lt h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuation_eq_one_of_isUnit w h1 ((IsLocalRing.notMem_maximalIdeal).1 hd))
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
  by_cases hTT : (∃ g ∈ G, g ≠ 0) ∨ (∃ g ∈ Gm, g ≠ 0)
  swap
  · push Not at hTT
    obtain ⟨hTG, hTm⟩ := hTT
    refine ⟨1, fun d => Valuation.one_apply_le_one _, fun x hx => Valuation.one_apply_eq_zero_iff.1 hx,
      fun g hg => ?_, fun g hg => ?_⟩
    · rw [hTm g hg, map_zero, map_zero]; exact zero_lt_one
    · rw [hTG g hg, map_zero, map_zero, Valuation.one_apply_of_ne_zero hfK]
      exact zero_lt_one
  set R : Subalgebra D (FractionRing D) := ⊥
  set IK : Set (FractionRing D) := algebraMap D (FractionRing D) '' (G : Set D)
  set N : Set (FractionRing D) := algebraMap D (FractionRing D) '' (Gm : Set D)
  have hnot : fK ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R IK := fun h => hf (hG ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isIntegralOverIdeal_of_mem_idealIntegralClosure (G : Set D) f h)
  have hN : N ⊆ (R : Set (FractionRing D)) := by
    rintro _ ⟨g, -, rfl⟩
    exact Subalgebra.algebraMap_mem _ g
  have hu : ∀ e ∈ Submodule.span R N, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (1 - e) := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_mem_span_algebraMap_eq (Gm : Set D) e he
    rw [hGm'] at hd
    have hun : IsUnit (1 - d) := by
      refine (IsLocalRing.notMem_maximalIdeal).1 fun h1 => ?_
      have := (IsLocalRing.maximalIdeal D).add_mem h1 hd
      rw [sub_add_cancel] at this
      exact (IsLocalRing.maximalIdeal.isMaximal D).ne_top ((Ideal.eq_top_iff_one _).2 this)
    obtain ⟨v, hv⟩ := hun
    have e1 : (1 : FractionRing D) - algebraMap D (FractionRing D) d = algebraMap D (FractionRing D) (v : D) := by
      rw [hv, map_sub, map_one]
    rw [e1]
    refine ⟨Subalgebra.algebraMap_mem _ _, (map_ne_zero_iff _ hinj).2 v.ne_zero, ?_⟩
    have e2 : (algebraMap D (FractionRing D) (v : D))⁻¹ = algebraMap D (FractionRing D) ((v⁻¹ : Dˣ) : D) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ ((map_ne_zero_iff _ hinj).2 v.ne_zero), ← map_mul, Units.inv_mul,
        map_one]
    rw [e2]
    exact Subalgebra.algebraMap_mem _ _
  have hJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties.spanQuotientsUnion_ne_top_of_not_mem (R := R) (I := IK) (f := fK) (N := N) hN hu hnot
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
    have hb0 : algebraMap D (FractionRing D) b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    exact ⟨algebraMap D (FractionRing D) a, CC.algebraMap_mem a, algebraMap D (FractionRing D) b,
      CC.algebraMap_mem b, hb0, mul_div_cancel₀ _ hb0⟩
  obtain ⟨V₀, hCV, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring (A := CC.toSubring)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties.spanQuotientsUnion R IK fK N) hJ
  set T : Finset (FractionRing D) :=
    ((G.filter (· ≠ 0)).image fun g => algebraMap D (FractionRing D) g / fK) ∪
    ((Gm.filter (· ≠ 0)).image fun g => algebraMap D (FractionRing D) g)
  have hTC : ∀ g ∈ G, algebraMap D (FractionRing D) g / fK ∈ CC := fun g hg =>
    Algebra.subset_adjoin (Or.inr ⟨algebraMap D (FractionRing D) g, ⟨g, hg, rfl⟩, rfl⟩)
  have hTm : ∀ g : D, algebraMap D (FractionRing D) g ∈ CC := fun g =>
    Algebra.subset_adjoin (Or.inl (Subalgebra.algebraMap_mem _ g))
  have hT : ∀ t ∈ T, V₀.valuation t < 1 := by
    intro t ht
    rcases Finset.mem_union.1 ht with ht | ht
    · simp only [Finset.mem_image, Finset.mem_filter] at ht
      obtain ⟨g, ⟨hg, -⟩, rfl⟩ := ht
      have hmem : (⟨_, hTC g hg⟩ : CC) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties.spanQuotientsUnion R IK fK N :=
        Ideal.subset_span (Or.inl ⟨algebraMap D (FractionRing D) g, ⟨g, hg, rfl⟩, rfl⟩)
      exact (ValuationSubring.mem_nonunits_iff _).1 (hsub ⟨_, hmem, rfl⟩)
    · simp only [Finset.mem_image, Finset.mem_filter] at ht
      obtain ⟨g, ⟨hg, -⟩, rfl⟩ := ht
      have hmem : (⟨_, hTm g⟩ : CC) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties.spanQuotientsUnion R IK fK N :=
        Ideal.subset_span (Or.inr ⟨g, hg, rfl⟩)
      exact (ValuationSubring.mem_nonunits_iff _).1 (hsub ⟨_, hmem, rfl⟩)
  have ht₀ : ∃ t ∈ T, t ≠ 0 := by
    rcases hTT with ⟨g, hg, hg0⟩ | ⟨g, hg, hg0⟩
    · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, hg0⟩, rfl⟩),
        div_ne_zero ((map_ne_zero_iff _ hinj).2 hg0) hfK⟩
    · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, hg0⟩, rfl⟩),
        (map_ne_zero_iff _ hinj).2 hg0⟩
  obtain ⟨t₀, ht₀T, ht₀0⟩ := ht₀
  obtain ⟨V, hVd, hCV', hVT⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion.exists_dvr_valuation_lt_one_of_finset CC.toSubring hFr V₀ hCV T hT t₀ ht₀T ht₀0
  have := hVd
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V, fun d => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation_le_one_iff V _).2 (hCV' (CC.algebraMap_mem d)),
    fun x hx => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V).zero_iff.1 hx, fun g hg => ?_, fun g hg => ?_⟩
  · by_cases hg0 : g = 0
    · rw [hg0, map_zero, map_zero]; exact zero_lt_one
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation_lt_one V ((map_ne_zero_iff _ hinj).2 hg0)
        (hVT _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, hg0⟩, rfl⟩)))
  · by_cases hg0 : g = 0
    · rw [hg0, map_zero, map_zero]
      exact pos_iff_ne_zero.2 fun h => hfK ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V).zero_iff.1 h)
    · have hgK : algebraMap D (FractionRing D) g ≠ 0 := (map_ne_zero_iff _ hinj).2 hg0
      have hlt := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation_lt_one V (div_ne_zero hgK hfK)
        (hVT _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, hg0⟩, rfl⟩)))
      have hpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V fK := pos_iff_ne_zero.2 fun h => hfK ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V).zero_iff.1 h)
      rw [map_div₀] at hlt
      exact (div_lt_one hpos).1 hlt

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationsOnDomains
