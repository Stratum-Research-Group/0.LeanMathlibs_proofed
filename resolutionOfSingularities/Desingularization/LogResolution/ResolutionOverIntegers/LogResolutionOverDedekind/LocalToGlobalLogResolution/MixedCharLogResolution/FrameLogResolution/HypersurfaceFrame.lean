import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CentersInNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedClosureLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryIdealNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceBoundarySnc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceComponentSubsingleton
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceBoundaryRadicalProduct
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousChartOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing in
theorem exists_isComponentFrame_isAdmissibleFrame (hNV : NormalizedClosureIsNormalVariety.{u} p) (hNQ : NormalizedClosureIsQuasiProjective.{u} p) (hNR : NormalizedClosureIsLogRegularOffBoundary.{u} p)
    (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0)
    (hF : IsAdmissibleFrame p true F) {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (hD : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D)
    (hS : IsFiberSaturated F D) (W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (hW : F.IsBlowupModel W) (O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (hO : O ∈ D 0)
    (KH : Type u) [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH)
    (hρ : IsResidueMap O ρ) :
    ∃ FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IsComponentFrame F W O ρ FH ∧ IsAdmissibleFrame p true FH := by
  obtain ⟨hOX, hODVR, hO1⟩ := (hD.1 0).2 O hO
  obtain ⟨hWv, hWinv, hWmod, hWq, -, hiff⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var hW
  have hOW' := (hiff O).2 ⟨hOX, hO1⟩
  have hOW : O ∈ W := hOW'.1
  have hker : ∀ x : O, ρ x = 0 ↔ ¬ IsUnitIn O (x : K) := hρ.2
  have h1 : (1 : K) ∈ radicalIn O (pullback F.X F.π O) :=
    ⟨O.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span hOW'.2⟩
  have hidl := Normalization.isCoherentIdeal_pullbackAlong (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.torusGradingAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizationIsFiniteChart p)
    (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizationInvariant p) hker hρ.1 hWv hOW (G := F.G) (G' := (trivialGrading : TorusGrading (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0)) hWinv
    (fun _ _ _ => Submodule.mem_top) hWq.1 hWq.2.1 h1
  have hch : ∀ A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → spec A ⊆ W → A ≤ O →
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((A.comap O.val).map ρ)) := fun A hA hAW hAO =>
    (Normalization.isNormalAffineChart_normalization_imagePoint (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizationIsFiniteChart p) hker hρ.1 hWv hOW hA hAW hAO).1
  have hinv : (trivialGrading : TorusGrading (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0).IsCoveredByHomogeneousCharts (normalizedClosure W O ρ) := by
    intro S hS
    obtain ⟨A, hA, hAW, hAO, hSA⟩ := hS
    exact ⟨_, hch A hA hAW hAO, LogRegularFrames.trivialGrading_isHomogeneous _, hSA, fun S' hS' => ⟨A, hA, hAW, hAO, hS'⟩⟩
  have hpπ : ∀ S ∈ normalizedClosure W O ρ, ((F.p : ℕ) : KH) ∈ pullbackAlong W O ρ (pullback F.X F.π) S := by
    intro S hS
    obtain ⟨A, hA, hAW, hAO, hSA⟩ := hS
    obtain ⟨RY, hRY, hRYO, hc⟩ := exists_center_of_mem_spec_normalization p hker hAW hAO hSA
    obtain ⟨R, hR, hdom⟩ := hWmod.1 RY hRY
    refine Submodule.subset_span ⟨((F.p : ℕ) : O), RY, hRY, hRYO, ?_, hc, ?_⟩
    · have : (((F.p : ℕ) : O) : K) = ((F.p : ℕ) : K) := by simp
      rw [this]
      exact Submodule.subset_span ⟨R, hR, hdom, F.pπ R hR⟩
    · rw [map_natCast]
  have htπ : ∀ S ∈ normalizedClosure W O ρ, ∀ i, algebraMap (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH (p.parameters i) ∈ pullbackAlong W O ρ (pullback F.X F.π) S := by
    intro S hS i
    obtain ⟨A, hA, hAW, hAO, hSA⟩ := hS
    obtain ⟨RY, hRY, hRYO, hc⟩ := exists_center_of_mem_spec_normalization p hker hAW hAO hSA
    obtain ⟨R, hR, hdom⟩ := hWmod.1 RY hRY
    refine Submodule.subset_span ⟨algebraMap (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) O (p.parameters i), RY, hRY, hRYO, ?_, hc, ?_⟩
    · exact Submodule.subset_span ⟨R, hR, hdom, hF.2.2.1 rfl R hR i⟩
    · exact (ρ.commutes (p.parameters i)).symm
  have hdeg : ∀ S ∈ normalizedClosure W O ρ, ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ (trivialGrading : TorusGrading (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0).IsHomogeneous A ∧
      S ∈ spec A ∧ spec A ⊆ normalizedClosure W O ρ ∧ ∃ T : Set KH, T ⊆ A ∧
      (∀ f ∈ T, f ∈ (trivialGrading : TorusGrading (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0).pc 0) ∧
      ∀ R' ∈ spec A, pullbackAlong W O ρ (pullback F.X F.π) R' = spanIn R' T := by
    intro S hS
    obtain ⟨A, hA, hAW, hAO, hSA⟩ := hS
    have hsub : spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((A.comap O.val).map ρ)) ⊆ normalizedClosure W O ρ :=
      fun S' hS' => ⟨A, hA, hAW, hAO, hS'⟩
    obtain ⟨T, -, hTA, -, hgen⟩ := hidl.1 _ (hch A hA hAW hAO) hsub
    exact ⟨_, hch A hA hAW hAO, LogRegularFrames.trivialGrading_isHomogeneous _, hSA, hsub, T, hTA, fun _ _ => Submodule.mem_top, hgen⟩
  refine ⟨EquivariantBoundaryVariety.mk (normalizedClosure W O ρ) trivialGrading (pullbackAlong W O ρ (pullback F.X F.π))
    (hNV K F hF W hW O hOW hODVR KH ρ hρ) hinv hidl.1 hidl.2 (hNR K F hF D hD hS W hW O hO KH ρ hρ)
    F.p F.p_prime F.p_nonunit hpπ hdeg,
    ⟨rfl, fun _ _ => rfl, rfl⟩, ?_⟩
  exact ⟨hF.1, hNQ K F hF W hW O hOW hODVR KH ρ hρ, fun _ => htπ, fun h => absurd h (by decide)⟩

theorem existsHypersurfaceFrame_of_normalizedClosure (hNV : NormalizedClosureIsNormalVariety.{u} p) (hNQ : NormalizedClosureIsQuasiProjective.{u} p) (hNR : NormalizedClosureIsLogRegularOffBoundary.{u} p) (hNormalizedTransform : TraceDivisorsAreSaturatedDivisorData.{u} p) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.ExistsHypersurfaceFrame.{u} p := by
  intro K _ _ _ F hF m D hD hS W hW O hO KH _ _ ρ hρ
  refine ⟨inferInstance, ?_⟩
  obtain ⟨FH, hH, hok⟩ := exists_isComponentFrame_isAdmissibleFrame p hNV hNQ hNR K F hF D hD hS W hW O hO KH ρ hρ
  exact ⟨FH, hH, hok, hNormalizedTransform K F hF D hD hS W hW O hO KH ρ hρ FH hH⟩

theorem existsHypersurfaceFrame_of_residueImageRegular_trace (hRH : RealizableDivisorNormalization.{u} p) (hRR : ResidueImageRegularNormalOffBoundary.{u} p) (hTraceFinite : TraceDivisorsFinite.{u} p) (hTS : TraceDivisorsSncOffBoundary.{u} p) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.ExistsHypersurfaceFrame.{u} p :=
  existsHypersurfaceFrame_of_normalizedClosure p (normalizedClosureIsNormalVariety p) (normalizedClosureIsQuasiProjective p) (normalizedClosureIsLogRegularOffBoundary_of_residueImage p hRR) (traceDivisorsAreSaturatedDivisorData_of_sncOffBoundary p hRH hRR hTraceFinite hTS)

theorem existsHypersurfaceFrame_of_traceDivisorsFinite_snc (hRH : RealizableDivisorNormalization.{u} p) (hTraceFinite : TraceDivisorsFinite.{u} p) (hTS : TraceDivisorsSncOffBoundary.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.ExistsHypersurfaceFrame.{u} p :=
  existsHypersurfaceFrame_of_residueImageRegular_trace p hRH (residueImageRegularNormalOffBoundary p) hTraceFinite hTS

theorem existsHypersurfaceFrame_of_traceDivisorsSncOffBoundary (hRH : RealizableDivisorNormalization.{u} p) (hTS : TraceDivisorsSncOffBoundary.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.ExistsHypersurfaceFrame.{u} p :=
  existsHypersurfaceFrame_of_traceDivisorsFinite_snc p hRH (traceDivisorsFinite p) hTS

theorem existsHypersurfaceFrame_of_traceSubsingleton_boundarySnc (hRH : RealizableDivisorNormalization.{u} p) (hSub : TraceComponentThroughResidueSubsingleton.{u} p) (hB : TraceBoundaryIsSncOffBoundary.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.ExistsHypersurfaceFrame.{u} p :=
  existsHypersurfaceFrame_of_traceDivisorsSncOffBoundary p hRH (traceDivisorsSncOffBoundary_of_traceBoundaryIsSnc p hSub hB)

theorem existsHypersurfaceFrame_of_traceBoundaryIsSncOffBoundary (hRH : RealizableDivisorNormalization.{u} p) (hB : TraceBoundaryIsSncOffBoundary.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.ExistsHypersurfaceFrame.{u} p :=
  existsHypersurfaceFrame_of_traceSubsingleton_boundarySnc p hRH (traceComponentThroughResidueSubsingleton p) hB

theorem existsHypersurfaceFrame_of_traceBoundaryRadical (hRH : RealizableDivisorNormalization.{u} p) (hRad : TraceBoundaryRadicalEqProdEquations.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.ExistsHypersurfaceFrame.{u} p :=
  existsHypersurfaceFrame_of_traceBoundaryIsSncOffBoundary p hRH (traceBoundaryIsSncOffBoundary_of_radicalEqProdEquations p hRad)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
