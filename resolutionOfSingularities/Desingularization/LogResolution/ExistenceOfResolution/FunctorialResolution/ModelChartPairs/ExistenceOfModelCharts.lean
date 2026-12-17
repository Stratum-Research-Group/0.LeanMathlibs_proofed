import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.CanonicalResolutionInCharZero
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ClopenRanges
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.DeformationModelCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.IdealPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.LocalModelConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.LocalModelExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.Domination
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.NormalizedBlowupOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.RegularityOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.SncOfNormalCrossingModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.RadicalSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.WittLocalization
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.ValuationTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.FieldsOfGivenCharacteristic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ExistenceOfModelCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.existsDeformationModelCharts_of_chartPair (p : ℕ) [Fact p.Prime] (hCP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ModelChartPairExists.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TowerEquivariantOnModel.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ExistsDeformationModelCharts.{u} p := by
  intro sB Bs s X ρ hO hMC hEq χ L γ hL hχ χB LB γB hLB hχB B hf _hZ
  obtain ⟨f, hf1, hf2⟩ := hf
  haveI : IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p}) := hL.2.1
  haveI : IsDomain (χB.S ⧸ Ideal.span {χB.C.equation p}) := hLB.2.1
  obtain ⟨y0⟩ : Nonempty (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p})))
  obtain ⟨-, -, -, -, hreg, -, -, -, hclc, hun, hgood⟩ := X.crs
  have hNS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X.V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isNormalScheme_of_isRegularLocalRing hreg
  have hNSB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme Bs.X.V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isNormalScheme_of_isRegularLocalRing Bs.X.crs.2.2.2.2.1
  have hCRS : ∃ (s' : ℕ) (BW : Fin s' → Set X.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p (𝟙 X.V ≫ X.str) (X.π.comap (𝟙 X.V)) BW :=
    ⟨s, X.B, by rw [Category.id_comp, Scheme.IdealSheafData.comap_id]; exact X.crs⟩
  obtain ⟨UB, i1, i2, i3, Kf, i4, i5, i6, MB, MV, MW, Bb, hx, hPk, W₁, hMod, hOp, hInv, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_local_model_package p sB Bs s X ρ hO hMC ⊤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.torusStable_top Bs X ρ) X.V (𝟙 _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.isNormalizedBlowup_id_top hNS) hCRS
      (χ.c.base y0)
  obtain ⟨⟨hcl, hC, hX, hπ, hBN, hBp⟩, -⟩ := hPk
  have hclV : IsClopen (((ρ ⁻¹ᵁ UB : X.V.Opens)) : Set X.V) := hcl.preimage ρ.base.hom.continuous
  have hR : Set.range χ.c.base ⊆ ((ρ ⁻¹ᵁ UB : X.V.Opens) : Set X.V) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.range_subset_of_isClopen χ.c hclV y0 hx
  have hRB : Set.range χB.c.base ⊆ (UB : Set Bs.X.V) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.range_subset_of_isClopen χB.c hcl ((Spec.map (CommRingCat.ofHom f)).base y0) ?_
    have h1 : χB.c.base ((Spec.map (CommRingCat.ofHom f)).base y0) = ρ.base (χ.c.base y0) :=
      congrArg (fun g : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) ⟶ Bs.X.V => g.base y0) hf2
    rw [h1]
    exact hx
  have hICB : ∀ x, IsIntegrallyClosed (MB.point x) := fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.isIntegrallyClosed_modelPoint hNSB UB.ι MB x
  have hICV : ∀ x, IsIntegrallyClosed (MV.point x) := fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.isIntegrallyClosed_modelPoint hNS (ρ ⁻¹ᵁ UB).ι MV x
  obtain ⟨A, σ, AB, σB, hAc, hAV, hσs, hσk, hπA, hABc, hABV, hσBs, hσBk, hπB, hΦ⟩ :=
    hCP X.V Bs.X.V X.π Bs.X.π ρ UB Kf MB MV hC hICB hICV χ χB hχ hχB hL.2.1 hLB.2.1 hR hRB
      hL.2.2.2.2.1 hLB.2.2.2.2.1 B.L.Φ f hf1 hf2
  have hpull : ∀ v, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero Bb).F.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero Bb).F.π (MV.point v) =
      MV.idealOfSheaf (X.π.comap (ρ ⁻¹ᵁ UB).ι) (MV.point v) := by
    intro v
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Bb.F.X Bb.F.π (MV.point v) = _
    rw [hX, hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.modelIdeal_pullback p Kf UB (ρ ⁻¹ᵁ UB) MB MV (ρ ∣_ UB) hC
      (fun w => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.dominates_of_compat MB MV _ hC w) _ v]
    rw [← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι, Scheme.IdealSheafData.comap_comp, ← hO.2.1]
  obtain ⟨O₀, i7, i8, i9, V₀, hAC, hF1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsAlgClosedPerfectUncountable p
  let e : ULift.{u} O₀ ≃+* O₀ := ULift.ringEquiv
  have hch : CharP (ULift.{u} O₀) p := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.charP_transfer e
  have hpf : PerfectRing (ULift.{u} O₀) p := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.perfectRing_transfer e
  letI alW : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p (ULift.{u} O₀)) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.intLocalizationToWitt p (ULift.{u} O₀)).toAlgebra
  have hAC' := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.algClosed_transferValuation e V₀ hAC
  have hF1' := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.semiF1_transferValuation e V₀ hF1
  have hEqv := hE sB Bs s X ρ hO hMC UB Kf MB MV Bb ⟨hcl, hC, hX, hπ, hBN, hBp⟩ (ULift.{u} O₀)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.transferValuation e V₀) hAC' hF1' hEq
  have hSnc : ∀ R ∈ MV.pointSpace, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero Bb).F.X (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero Bb).F.π) R := by
    rintro R ⟨v, rfl⟩
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.function_field_models_snc_of_snc_of_normal_crossings (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.snc_of_good_principal_boundary (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) X.V X.π X.B hreg hclc hun hgood
      (ρ ⁻¹ᵁ UB).toScheme (ρ ⁻¹ᵁ UB).ι Kf MV v
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt at h ⊢
    rw [hpull v]
    exact h
  refine ⟨Kf, Kf, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Algebra.id Kf,
    inferInstance, Bb.F, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero Bb, MV.pointSpace, ULift.{u} O₀, inferInstance, hch, hpf, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.transferValuation e V₀,
    alW, hBp, ?_, hAC', hF1', ⟨hSnc, hInv, hEqv, W₁, hMod, hOp⟩, A, σ, AB, σB, hAc, hAV, hσs, hσk, ?_, hABc, ?_, hσBs,
    hσBk, ?_, ?_⟩
  · rw [← hBN]
    exact ⟨Bb.N_pos, Bb.snc⟩
  · intro R hRA
    obtain ⟨v, rfl⟩ := hAV hRA
    rw [hpull v]
    exact hπA _ hRA
  · rw [hX]
    exact hABV
  · intro R hRA
    rw [hπ]
    exact hπB R hRA
  · intro sB
    rw [hΦ sB]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ExistenceOfModelCharts
