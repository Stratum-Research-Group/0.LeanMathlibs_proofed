import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.BoundaryNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.Specialization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.WittLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.ComparisonRing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.primeFieldHom (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p →+* O :=
  (ZMod.castHom (dvd_refl p) O).comp ULift.ringEquiv.toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.specializes_iff_in_open {Y : Scheme.{u}} (U : Y.Opens) (a b : U.toScheme) :
    a ⤳ b ↔ U.ι.base a ⤳ U.ι.base b :=
  (U.ι.isOpenEmbedding.isInducing.specializes_iff).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.opens_ι_base_mk {Y : Scheme.{u}} (U : Y.Opens) (y : Y) (h : y ∈ U) : U.ι.base ⟨y, h⟩ = y := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_chart_models_of_comparison_ring (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ExistsChartModelRing.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsChartModel.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb H hZ
  haveI : IsOpenImmersion χ.c := H.2.2.2.2.2.2.1
  obtain ⟨R, iW, iY, MW, MY, hA, hB, hRT, hMT, hW, hY, hD⟩ := hM s T Θ X J K W ν χ L γ tb Jb H hZ
  obtain ⟨hι, hιb, hft, hC, hCF, hCb, hCbF, hred, hπ, hπb, hS, hSb⟩ := hA
  classical
  have hmem : ∀ w : W, ν.base w ∈ Set.range χ.c.base → w ∈ ν ⁻¹ᵁ χ.c.opensRange := fun w h => by
    simpa [Scheme.Hom.coe_opensRange] using h
  let ptW : W → Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField := fun w =>
    if h : w ∈ ν ⁻¹ᵁ χ.c.opensRange then MW.point ⟨w, h⟩ else ⊥
  have hptW : ∀ w (h : w ∈ ν ⁻¹ᵁ χ.c.opensRange), ptW w = MW.point ⟨w, h⟩ := fun w h => dif_pos h
  refine ⟨R.GenericField, inferInstance, inferInstance, inferInstance, R.SpecialField, inferInstance, inferInstance, inferInstance,
    R.frameRank, R.genericFrame, R.specialFrame, R.reduction, R.doubleChart, R.genericGenerators, R.specialGenerators, ptW, MY.point, hι, hιb, hft, hC, hCF, hCb, hCbF, hred, hπ, hπb, hS, hSb,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hptW w (hmem w hw)]
    exact (hW.1 ⟨w, hmem w hw⟩).1
  · intro y
    exact (hY.1 y).1
  · intro w₁ w₂ h₁ h₂
    rw [hptW w₁ (hmem w₁ h₁), hptW w₂ (hmem w₂ h₂)]
    let a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ := ⟨w₁, hmem w₁ h₁⟩
    let b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ := ⟨w₂, hmem w₂ h₂⟩
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.specializes_iff_in_open _ a b).symm.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.specializes_iff_modelPoint_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) MW a b).1
  · intro y₁ y₂
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelPointOrder.specializes_iff_modelPoint_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) MY y₁ y₂).1
  · intro O _ _ _ Vp hAC hF1
    let a1 : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.intLocalizationToWitt p O).toAlgebra
    let a2 : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) O := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.primeFieldHom p O).toAlgebra
    obtain ⟨hRC, hMP⟩ := hB O Vp hAC hF1
    refine ⟨a1, a2, hRC, hMP, ?_⟩
    intro w y hwy
    obtain ⟨j, τb, hCh, hCorr, ⟨P', hP'ν, hP'c⟩, ⟨ρ', hρ', hρc⟩⟩ := hwy
    have hL1 : IsLocalRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hCh.2
    have hL2 : IsLocalRing O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isLocalRing_of_perfectValuation Vp
    have hrange : Set.range P'.base ⊆ Set.range (ν ⁻¹ᵁ χ.c.opensRange).ι.base := by
      rintro _ ⟨x, rfl⟩
      refine ⟨⟨P'.base x, ?_⟩, rfl⟩
      apply hmem
      have : ν.base (P'.base x) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base x := by rw [← hP'ν]; rfl
      rw [this, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint]
      exact ⟨_, rfl⟩
    let P'C := IsOpenImmersion.lift (ν ⁻¹ᵁ χ.c.opensRange).ι P' hrange
    have hfac : P'C ≫ (ν ⁻¹ᵁ χ.c.opensRange).ι ≫ ν = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by
      rw [← Category.assoc, IsOpenImmersion.lift_fac, hP'ν]
    obtain ⟨P, τ, hc, hu, ht, -, -⟩ := hD O Vp hAC hF1 j τb hCh hCorr hL1 hL2 P'C ρ' hfac hρ'
    have hcw : P'.base (IsLocalRing.closedPoint _) = w :=
      hP'c _ (IsLocalRing.isClosed_singleton_closedPoint _)
    have hcy : ρ'.base (IsLocalRing.closedPoint O) = y :=
      hρc _ (IsLocalRing.isClosed_singleton_closedPoint _)
    have hwm : w ∈ ν ⁻¹ᵁ χ.c.opensRange := by
      obtain ⟨z, hz⟩ := hrange ⟨IsLocalRing.closedPoint _, rfl⟩
      rw [← hcw, ← hz]
      exact z.2
    have hPC : P'C.base (IsLocalRing.closedPoint _) = ⟨w, hwm⟩ := by
      apply Subtype.ext
      have : (ν ⁻¹ᵁ χ.c.opensRange).ι.base (P'C.base (IsLocalRing.closedPoint _)) =
          P'.base (IsLocalRing.closedPoint _) := by
        have h := congrArg (fun f : _ ⟶ W => f.base (IsLocalRing.closedPoint _))
          (IsOpenImmersion.lift_fac (ν ⁻¹ᵁ χ.c.opensRange).ι P' hrange)
        exact h
      exact this.trans hcw
    refine ⟨P, τ, hc, ?_, ?_⟩
    · rw [hptW w hwm, ← hPC]
      exact hu
    · rw [← hcy]
      exact ht

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.ComparisonRing
