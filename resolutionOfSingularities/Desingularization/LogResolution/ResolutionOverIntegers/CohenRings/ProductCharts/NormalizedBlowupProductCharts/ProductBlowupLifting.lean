import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ClosedUnitBallCenters
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection

namespace ProductChartBlowup

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace CenterOnProductPullback

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
variable {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem exists_center_on_prodPullback_comap_eq (hB : NormalizedBlowupChartProductChartComm kb) (hnf : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite kb) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (Ib : IdealSheaf kb yy.tiltData.Kb) (hI : IsCoherentIdeal yy.tiltData.T.Fb.X Ib) (ζ : yy.A.Point) (z : TiltPoint Vp kb yy.A.K)
    (τ : TiltPoint Vp kb yy.tiltData.Kb) (hζ : ζ ∈ yy.A.F.tube yy.A.space) (hz : LiesOverSeminormPoint z ζ) (hτ : TiltPointRestriction.IsRestriction yy.ib z τ)
    (Rb : Subalgebra kb yy.tiltData.Kb) (hRb : IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb) :
    ∃ R', Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCenterOnBlowup yy.A.F (prodPullbackIdeal yy Ib) ζ R' ∧ R'.comap yy.ib = Rb := by
  have hb0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing kb
  have hg0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := kb) hb0
  have hv0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := kb) hb0 hg0
  have hi0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties (k := kb) hb0 hg0 hv0
  have hAB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties kb := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties kb
  have hAG := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.homogeneousDecomposition_of_spec (k := kb) hAB
  have hAV : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties kb := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.varietyProperties_of_subalgebraSpecProperties (k := kb) hAB hAG
  obtain ⟨hRbn, w, hw, hwc⟩ := hRb
  obtain ⟨hwR, hwv⟩ := point_eq_comap_and_toFun_eq_of_isRestriction yy.ib hz hτ hw
  obtain ⟨-, -, R₀, hR₀X, hζR₀⟩ := hζ
  obtain ⟨i, hi⟩ := yy.D.cover R₀ hR₀X
  obtain ⟨h, hh, h0, hAi⟩ := NormalizedBlowupProductChart.exists_chartAlgebra_eq_productChart yy i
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
  have hi' : R₀ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart yy.ib yy.prod.β (yy.prod.tiltChart i).Rb h) := hAi ▸ hi
  have hc0 : R₀.comap yy.ib ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.prod.tiltChart i).Rb :=
    WeightedProductChart.comap_mem_spec_of_mem_spec_productChart yy.ib yy.prod.β yy.prod.indep _ hh h0 hi'
  have hwc0 : w.IsCentredAt (R₀.comap yy.ib) := isCenteredAt_comap_of_hasCenter yy.ib hwR hwv hζR₀
  obtain ⟨Rbb, hRbbX, -, -, -, -, -, -, hdomb⟩ := id hRbn
  have hwcb : w.IsCentredAt Rbb := isCentredAt_of_dominates hwc hdomb
  have heq : Rbb = R₀.comap yy.ib := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties.eq_of_isCentredAt yy.tiltData.T.Fb.var hRbbX (hRbX hc0) hwcb hwc0
  have hle : (yy.prod.tiltChart i).Rb ≤ Rb := by
    refine (TiltSeminormPointsCoverOfMoveRefinement.le_of_mem_spec hc0).trans ?_
    rw [← heq]; exact hdomb.1
  obtain ⟨s, hs, hs0, hRbs⟩ :=
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties.mem_normalizedBlowup_and_le_iff_of_isGeneratedOn hb0 hv0 yy.tiltData.T.Fb.var hRbX ⟨hSR, hS⟩).1 ⟨hRbn, hle⟩
  have hAbC : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart (yy.prod.tiltChart i).Rb S s) :=
    (hnf (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties.fg_adjoin_union_div s hRbC.1 hSf)
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties.isFractionField_mono (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hRbC.2.1)).1
  have hRbAb := NormalizedBlowupProductChart.le_normalizedBlowupChart (yy.prod.tiltChart i).Rb S s
  have hhAb : h ∈ Algebra.adjoin kb ((yy.ib '' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart (yy.prod.tiltChart i).Rb S s : Set yy.tiltData.Kb)) ∪
      Set.range yy.prod.β) :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hRbAb)) hh
  have hAbRb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart (yy.prod.tiltChart i).Rb S s ≤ Rb := (hb0.spec_iff.1 hRbs).2.1
  have hblc : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.normalizedBlowupChart (yy.D.A i) (yy.ib '' S) (yy.ib s) =
      productChart yy.ib yy.prod.β (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart (yy.prod.tiltChart i).Rb S s) h := by
    rw [hAi]; exact hB _ _ yy.ib yy.prod.β yy.prod.indep yy.prod.gen _ h S s hRbC hSf hSR hs hs0 hh h0
  have hDA : yy.D.A i ≤ closedUnitBall ζ := fun x hx => by
    have hr := TiltSeminormPointsCoverOfMoveRefinement.le_of_mem_spec hi hx
    exact mem_closedUnitBall_iff.2 ⟨hζR₀.1 hr, (hζR₀.2 _ hr).1⟩
  have hD : productChart yy.ib yy.prod.β (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart (yy.prod.tiltChart i).Rb S s) h ≤ closedUnitBall ζ := by
    unfold productChart
    refine Algebra.adjoin_le ?_
    rintro x ((⟨a, ha, rfl⟩ | ⟨j, rfl⟩) | hx)
    · have haR : a ∈ Rb := hAbRb ha
      have h1 := hwc.1 haR
      rw [hwR] at h1
      refine mem_closedUnitBall_iff.2 ⟨h1, ?_⟩
      rw [← hwv a]; exact (hwc.2 a haR).1
    · refine hDA ?_
      rw [hAi]; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    · rw [Set.mem_singleton_iff] at hx; subst hx
      refine hDA ?_
      rw [hAi]; exact Algebra.subset_adjoin (Or.inr rfl)
  obtain ⟨R', hR'D, hζR'⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties.exists_mem_spec_hasCenter (w := ζ) (fun x hx => (mem_closedUnitBall_iff.1 (hD hx)).1)
    (fun f hf => (mem_closedUnitBall_iff.1 (hD hf)).2)
  have hs0' : yy.ib s ≠ 0 := fun h' => hs0 ((map_eq_zero yy.ib).1 h')
  have hR'n : R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalizedBlowup yy.A.F.X (prodPullbackIdeal yy Ib) :=
    ((Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.mem_normalizedBlowup_and_le_iff_of_isGeneratedOn hAB hAV yy.A.F.var hsub hgen).2 ⟨yy.ib s, ⟨s, hs, rfl⟩, hs0', hblc ▸ hR'D⟩).1
  have hc' : R'.comap yy.ib ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart (yy.prod.tiltChart i).Rb S s) :=
    WeightedProductChart.comap_mem_spec_of_mem_spec_productChart yy.ib yy.prod.β yy.prod.indep _ hhAb h0 hR'D
  have hwc' : w.IsCentredAt (R'.comap yy.ib) := isCenteredAt_comap_of_hasCenter yy.ib hwR hwv hζR'
  exact ⟨R', ⟨hR'n, hζR'⟩, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties.eq_of_isCentredAt (hv0.spec_var hAbC) hc' hRbs hwc' hwc⟩

end

end CenterOnProductPullback

theorem centerOnBlowupLiftsToProductBlowup_of_chartComm (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hB : NormalizedBlowupChartProductChartComm kb) : CenterOnBlowupLiftsToProductBlowup kb := by
  intro p _ O _ _ _ Vp Λ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hS yy Ib hI hC ζ z τ hζ hz hτ Rb hRb
  exact CenterOnProductPullback.exists_center_on_prodPullback_comap_eq hB (fun h1 h2 => @Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.normalization_finite kb _ _ _ _ _ _ h1 h2) yy Ib hI ζ z.1 τ hζ hz hτ Rb hRb

end ProductChartBlowup

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection
