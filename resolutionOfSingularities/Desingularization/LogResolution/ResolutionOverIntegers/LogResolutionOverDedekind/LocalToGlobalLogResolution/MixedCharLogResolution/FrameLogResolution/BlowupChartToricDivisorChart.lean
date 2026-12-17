import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StarSubdivisionSetting
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StarBaseChangeDivisorChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LargerMonoidToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SaturatedMonoidToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncLocusOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FramedDivisorCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionBlowup Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (saturationClosure)
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem blowupChartIsToricLogChart_divisorChartStructureAt {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ} (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)
    (hGS : IsGoodChartSpace p F D V) (η : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (hηV : η ∈ V) (h1η : (1 : K) ∉ pullback F.X F.π η)
    (hS : StarSubdivisionSetting (divisorChartStructureAt p ⟨K, F, nD, D⟩) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) V η) :
    BlowupChartToric.BlowupChartIsToricLogChart (divisorChartStructureAt p ⟨K, F, nD, D⟩) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) V η := by
  intro J hJ hJoff A r c d e Q y W a₀ hch hAV Γ hGen hΓfin hΓQ j hj
  have hrad := hS.radicalIn_blowupChart J hJ hJoff A r c d e Q y W a₀ hch hAV Γ hGen hΓfin hΓQ j hj
  obtain ⟨hA, hQfg, hQsat, hgen, hok, hmem, ha₀, hord, -⟩ := hch
  obtain ⟨α, hFOK, hDD, hOver, -, ⟨T⟩, hB, hU, hPts⟩ := exists_isDivisorChartWitness_of_isEtaleChart hok
  have hcosα : ∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → ∃ γ ∈ Γ, IsUnitIn R (laurentMonomial e γ) := by
    intro R hR hu
    have hRV := hAV hR
    have h1R : (1 : K) ∈ pullback F.X F.π R := by
      rw [(hB R hR).1]
      have h1 : (1 : K) = (⟨(unitMonomial e α)⁻¹, hu.2.2⟩ : R) • unitMonomial e α := by
        rw [Subalgebra.smul_def]; exact (inv_mul_cancel₀ hu.2.1).symm
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hRη : ¬ R ≤ η := by
      intro hle
      apply h1η
      have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
      have hpidl : IsCoherentIdeal V (pullback F.X F.π) :=
        (hI.pull_idl F.var (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder.isOpenSubspace_self hGS.2.2.1) hGS.2.2.2.1 F.idl).1
      rw [hI.gen hGS.2.2.1 hpidl hRV hηV hle]
      exact Submodule.subset_span h1R
    have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.isNoetherianRing p
    obtain ⟨s, ⟨γ, hγ, rfl⟩, hs⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenGenerators.exists_isUnitIn_generator_of_one_mem hR hGen (hJoff R hRV hRη)
    exact ⟨γ, hγ, hs⟩
  set Q'' := AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ) with hQ''
  have hQQ'' : Q ≤ Q'' := fun q hq => AddSubmonoid.subset_closure (Or.inl hq)
  have hQM : Q ≤ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'' := hQQ''.trans (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation Q'')
  have hMfg : (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'').FG := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation Q'' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.fg_closure_union_of_finite hQfg (hΓfin.image _))
  have hjc := exists_add_nsmul_mem_of_mem_saturation hQsat hΓQ (hΓQ hj) (Q' := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'') (fun q hq => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.1 hq)
  have hcos' : ∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → ∃ γ ∈ Q, γ - j ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'' ∧ IsUnitIn R (unitMonomial e γ) := by
    intro R hR hu
    obtain ⟨γ, hγ, hU⟩ := hcosα R hR hu
    exact ⟨γ, hΓQ hγ, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation Q'' (AddSubmonoid.subset_closure (Or.inr ⟨γ, hγ, rfl⟩)), hU⟩
  have hgen' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.closure_eq_top_of_le hgen hQM
  have hT' : IsToric (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'') := ⟨hMfg, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem _, hgen'⟩
  obtain ⟨hA'c, ⟨T'⟩⟩ := starBaseChangeDivisorChart p K A Q e α a₀ hA T (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'') j hT' hQM (hΓQ hj) hjc hcos'
  have h2 := adjoin_unitMonomial_eq_normalization A e (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'') Q'' hA'c.2.2 (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation Q'') (fun q hq => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.1 hq)
  have hblc : normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j) =
      Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((A : Set K) ∪ {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'', f = unitMonomial e q}) := by
    unfold normalizedBlowupChart
    exact (congrArg Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.adjoin_union_div_unitMonomial_eq hmem Γ j)).trans h2.symm
  have hrad' : ∀ R' ∈ spec (Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((A : Set K) ∪ {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'', f = unitMonomial e q})),
      radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R') = radicalIn R' {unitMonomial e a₀} := by
    rw [← hblc]; exact hrad
  have hint : IsInterior (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'') a₀ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isInterior_of_le hgen hQM ha₀ hord
  have hAA' : A ≤ Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((A : Set K) ∪ {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'', f = unitMonomial e q}) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hmem' : ∀ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'', unitMonomial e q ∈
      Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((A : Set K) ∪ {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'', f = unitMonomial e q}) :=
    fun q hq => Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
  have hdown := unitPointsOfLargerMonoidChartMemSpec p K F D A Q (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'') e α a₀ hFOK hDD hOver hA ⟨hQfg, hQsat, hgen⟩ ⟨ha₀, hord⟩ T hB
    hU hPts hT' hQM hA'c hrad'
  have hspecN : spec (normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j)) ⊆ normalizedBlowup V J := fun R' hR' =>
    (((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p).charts hS.var hAV hGen).mpr
      ⟨laurentMonomial e j, ⟨j, hj, rfl⟩, Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e j, hR'⟩).1
  refine ⟨Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'', rfl, hQM, hspecN, hblc ▸ hAA', ?_⟩
  rw [hblc]
  refine ⟨hA'c, hMfg, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem _, hgen', ⟨F, nD, D, α, rfl, hFOK, hDD, ?_, rfl, ⟨T'⟩, ?_, ?_,
    hasLogCoordinatesOnUnitLocus_of_le hgen hQM hmem' hdown hPts⟩, fun a ha => hmem' a ha, hint.1, hint.2, hrad'⟩
  · intro R' hR'
    obtain ⟨R, hR, hd⟩ := exists_mem_spec_dominates_of_le hAA' hR'
    obtain ⟨x, hx, hdx⟩ := hOver R hR
    exact ⟨x, hx, dominates_trans hd hdx⟩
  · intro R' hR'
    obtain ⟨R, hR, hd⟩ := exists_mem_spec_dominates_of_le hAA' hR'
    have hloc : IsLocalSubalgebra R' := by obtain ⟨P, hP, rfl⟩ := hR'; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hP
    exact ⟨pullback_eq_spanIn_of_dominates F hOver hR hloc hd (hB R hR).1, hrad' R' hR'⟩
  · intro R' hR' hu
    exact hU R' (hdown R' hR' hu) hu

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FramedDivisorCharts
