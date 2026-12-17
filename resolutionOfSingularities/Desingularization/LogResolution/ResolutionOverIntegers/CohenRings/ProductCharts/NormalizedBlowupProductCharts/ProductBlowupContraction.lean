import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupProjectionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SncOfProductChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection

namespace ProductChartBlowup

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace NormalizedBlowupProductChart

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
variable {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem exists_chartAlgebra_eq_productChart (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (i : yy.D.ι) :
    ∃ h : yy.A.K, h ∈ Algebra.adjoin kb ((yy.ib '' ((yy.prod.tiltChart i).Rb : Set yy.tiltData.Kb)) ∪ Set.range yy.prod.β) ∧
      h ≠ 0 ∧ yy.D.A i = productChart yy.ib yy.prod.β (yy.prod.tiltChart i).Rb h := by
  obtain ⟨P0, hP0c, hP0, -⟩ := yy.prod.hh_pol i
  by_cases h0 : yy.prod.hh i = 0
  · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
    rw [yy.prod.A_eq i, h0, ProductPullbackNormAndSncPrincipal.productChart_zero_eq_one]
  · exact ⟨_, hP0 ▸ ProductPullbackNormAndSncPrincipal.aeval_map_mem_adjoin_of_coeff_mem _ _ _ P0 hP0c, h0, yy.prod.A_eq i⟩

theorem prod_tiltCoord_pow_exponent_mem_tiltChart (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (i : yy.D.ι) :
    (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ∈ (yy.prod.tiltChart i).Rb := by
  obtain ⟨-, ⟨e, -, hxX⟩, -⟩ := yy.tiltData.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (yy.prod.tiltChart_mem i)
  exact prod_mem fun a _ => pow_mem (by
    rw [show yy.tiltData.tiltCoord a = _ from (hxX a).2.1.symm]; exact ((yy.prod.tiltChart i).XRb (e a)).2) _

theorem le_normalizedBlowupChart {k K : Type u} [CommRing k] [Field K] [Algebra k K] (A : Subalgebra k K) (S : Set K) (s : K) :
    A ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart A S s := by
  intro x hx
  refine Algebra.subset_adjoin ?_
  show IsIntegral _ x
  exact isIntegral_algebraMap (R := Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S))
    (x := ⟨x, Algebra.subset_adjoin (Or.inl hx)⟩)

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
variable {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem comap_mem_normalizedBlowup_and_exists_productChart (hB : NormalizedBlowupChartProductChartComm kb) (hnf : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite kb) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (Ib : IdealSheaf kb yy.tiltData.Kb) (hI : IsCoherentIdeal yy.tiltData.T.Fb.X Ib) (R' : Subalgebra kb yy.A.K)
    (hn : R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalizedBlowup yy.A.F.X (prodPullbackIdeal yy Ib)) :
    R'.comap yy.ib ∈ normalizedBlowup yy.tiltData.T.Fb.X Ib ∧
      ∃ (Ab : Subalgebra kb yy.tiltData.Kb) (h : yy.A.K), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart Ab ∧ (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ∈ Ab ∧
        h ∈ Algebra.adjoin kb ((yy.ib '' (Ab : Set yy.tiltData.Kb)) ∪ Set.range yy.prod.β) ∧ h ≠ 0 ∧
        R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart yy.ib yy.prod.β Ab h) := by
  have hb0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing kb
  have hg0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := kb) hb0
  have hv0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := kb) hb0 hg0
  have hi0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties (k := kb) hb0 hg0 hv0
  have hAB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties kb := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties kb
  have hAG := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.homogeneousDecomposition_of_spec (k := kb) hAB
  have hAV : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties kb := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.varietyProperties_of_subalgebraSpecProperties (k := kb) hAB hAG
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := id hn
  obtain ⟨i, hi⟩ := yy.D.cover R hR
  obtain ⟨h, hh, h0, hAi⟩ := exists_chartAlgebra_eq_productChart yy i
  have hsub : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.D.A i) ⊆ yy.A.F.X := (yy.D.chart i).2
  obtain ⟨hRbC, hRbX, -⟩ := yy.tiltData.T.chRb _ (yy.prod.tiltChart_mem i)
  obtain ⟨S, hSf, hSR, -, hS⟩ := hI _ hRbC hRbX
  have hgen : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsGeneratedOn (yy.D.A i) (prodPullbackIdeal yy Ib) (yy.ib '' S) := by
    refine ⟨?_, ?_⟩
    · rw [hAi]; rintro _ ⟨x, hx, rfl⟩; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hSR hx, rfl⟩))
    · intro R1 hR1
      rw [hAi] at hR1
      have hc : R1.comap yy.ib ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.prod.tiltChart i).Rb :=
        WeightedProductChart.comap_mem_spec_of_mem_spec_productChart yy.ib yy.prod.β yy.prod.indep _ hh h0 hR1
      show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R1 (yy.ib '' pullback yy.tiltData.T.Fb.X Ib (R1.comap yy.ib)) = _
      rw [hi0.pull_self yy.tiltData.T.Fb.var hI (hRbX hc), hS _ hc, ProductPullbackNormAndSncPrincipal.spanIn_image_spanIn_comap]
  have hAle : yy.D.A i ≤ R' := (TiltSeminormPointsCoverOfMoveRefinement.le_of_mem_spec hi).trans hdom.1
  obtain ⟨s', ⟨s, hs, rfl⟩, hs0, hR's⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.mem_normalizedBlowup_and_le_iff_of_isGeneratedOn hAB hAV yy.A.F.var hsub hgen).1 ⟨hn, hAle⟩
  have hs0' : s ≠ 0 := fun h => hs0 (by rw [h, map_zero])
  rw [hAi, hB _ _ yy.ib yy.prod.β yy.prod.indep yy.prod.gen _ h S s hRbC hSf hSR hs hs0' hh h0] at hR's
  have hRbAb := le_normalizedBlowupChart (yy.prod.tiltChart i).Rb S s
  have hhAb : h ∈ Algebra.adjoin kb ((yy.ib '' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart (yy.prod.tiltChart i).Rb S s : Set yy.tiltData.Kb)) ∪
      Set.range yy.prod.β) :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hRbAb)) hh
  have hcomap : R'.comap yy.ib ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart (yy.prod.tiltChart i).Rb S s) :=
    WeightedProductChart.comap_mem_spec_of_mem_spec_productChart yy.ib yy.prod.β yy.prod.indep _ hhAb h0 hR's
  have hAbC : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart (yy.prod.tiltChart i).Rb S s) :=
    (hnf (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties.fg_adjoin_union_div s hRbC.1 hSf)
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties.isFractionField_mono (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hRbC.2.1)).1
  refine ⟨((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties.mem_normalizedBlowup_and_le_iff_of_isGeneratedOn hb0 hv0 yy.tiltData.T.Fb.var hRbX ⟨hSR, hS⟩).2 ⟨s, hs, hs0', hcomap⟩).1,
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart (yy.prod.tiltChart i).Rb S s, h, hAbC, hRbAb (prod_tiltCoord_pow_exponent_mem_tiltChart yy i), hhAb, h0, hR's⟩

end

end NormalizedBlowupProductChart

theorem centerOnProductBlowupContractsToBlowup_of_chartComm (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hB : NormalizedBlowupChartProductChartComm kb) : CenterOnProductBlowupContractsToBlowup kb := by
  intro p _ O _ _ _ Vp Λ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hS yy Ib hI hC ζ z τ hζ hz hτ R' hR'
  exact NormalizedBlowupProductChart.comap_mem_normalizedBlowup_and_exists_productChart hB (fun h1 h2 => @Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.normalization_finite kb _ _ _ _ _ _ h1 h2) yy Ib hI R' hR'.1

end ProductChartBlowup

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection
