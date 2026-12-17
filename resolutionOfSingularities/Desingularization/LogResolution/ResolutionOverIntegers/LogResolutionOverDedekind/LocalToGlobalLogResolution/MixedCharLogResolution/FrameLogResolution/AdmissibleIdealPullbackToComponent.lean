import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ImagePointNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ImagePointNormalOffBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

section
variable {K KH : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH]

theorem isPrincipalAt_pullbackAlong_residueSubalgebra {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hW : F.IsBlowupModel W)
    {O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH) (hρ : IsResidueMap O ρ)
    {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hJ : F.IsAdmissibleIdeal F.X J) :
    ∀ R ∈ W, R ≤ O → IsPrincipalAt (pullback F.X J) R → IsPrincipalAt (pullbackAlong W O ρ (pullback F.X J)) (residueSubalgebra O ρ R) := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hv := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p
  obtain ⟨hWv, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var hW
  have hq := isAdmissibleIdeal_pullback_of_isBlowupModel p hW hJ
  intro R hR hRO ⟨g, hg⟩
  obtain ⟨A, hA, hRA, hAW⟩ := hv.pt hWv hR
  obtain ⟨T, -, hTA, -, hT⟩ := hq.1 A hA hAW
  have hAR : A ≤ R := RadiusTorsor.le_of_mem_spec hRA
  have hRl : IsLocalSubalgebra (imagePoint O ρ R) := isLocalSubalgebra_imagePoint ρ hRO (hb.spec_iff.1 hRA).1
  have e := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ImagePoint.pullbackAlong_eq_spanIn_image hb hv hI hWv hq.1 hρ.2 hAW (hAR.trans hRO) ⟨hTA, hT⟩ hRl (imagePoint_mono hAR)
  have hgR : g ∈ R := ((hI.at_pt (isOpenSubspace_self p hWv) hq.1 hR).1) (by rw [hg]; exact Submodule.subset_span rfl)
  have hgO : g ∈ O := hRO hgR
  have h₁ : R ≤ preimageSubalgebra ρ (imagePoint O ρ R) := fun y hy => mem_comap.2 ⟨hRO hy, ⟨⟨y, hRO hy⟩, hy, rfl⟩⟩
  have hTg : spanIn R T = spanIn R {g} := by rw [← hT R hRA, hg]
  refine ⟨ρ ⟨g, hgO⟩, ?_⟩
  show pullbackAlong W O ρ (pullback F.X J) (imagePoint O ρ R) = _
  rw [e]
  apply Set.Subset.antisymm
  · intro z hz
    refine (Submodule.span_le.2 ?_) hz
    rintro _ ⟨y, hyT, rfl⟩
    have hy : (y : K) ∈ spanIn R {g} := by rw [← hTg]; exact Submodule.subset_span hyT
    obtain ⟨_, hm⟩ := map_mem_spanIn_image_of_mem_spanIn h₁ (by simpa using hgO) hy
    refine (Submodule.span_mono ?_) hm
    rintro _ ⟨y', hy', rfl⟩
    have : y' = ⟨g, hgO⟩ := Subtype.ext hy'
    rw [this]; rfl
  · intro z hz
    refine (Submodule.span_le.2 ?_) hz
    rintro _ rfl
    have hgs : g ∈ spanIn R T := by rw [hTg]; exact Submodule.subset_span rfl
    obtain ⟨_, hm⟩ := map_mem_spanIn_image_of_mem_spanIn h₁ (fun t ht => hRO (hAR (hTA ht))) hgs
    exact hm

end

theorem admissibleIdealPullbackToComponent_of_imagePointNormalOffBoundary (hN : ImagePointNormalOffBoundary.{u} p) : AdmissibleIdealPullbackToComponent.{u} p := by
  intro K _ _ _ F hF m D hDD hDS W hW O hO KH _ _ ρ hρ FH hH J hJ
  obtain ⟨hOX, -, hO1⟩ := (hDD.1 0).2 O hO
  refine ⟨isAdmissibleIdeal_pullbackAlong p hW hOX hO1 ρ hρ FH hH hJ, isPrincipalAt_pullbackAlong_residueSubalgebra p hW ρ hρ hJ, ?_⟩
  intro a b x ha hb w' hw'
  obtain ⟨R0, hR0O, hloc, hR0X, hR01, hcen, hsupp, ⟨A, hAR0, hsp⟩, hnorm⟩ := exists_liftAlongResidueMap_of_mem_tube p hW ρ hρ FH hH w' hw'.1.1
  refine ⟨liftAlongResidueMap ρ w' R0 hR0O hloc, ⟨⟨⟨hR0X, hR01, hcen⟩, ?_⟩, ?_⟩,
    ⟨hR0O, hsupp A hAR0 hsp (hN K F hF D hDD O hO KH ρ hρ R0 hR0X hR01 hR0O), fun y hy => liftAlongResidueMap_toFun ρ y hy⟩⟩
  · rw [hnorm F.π ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).self F).2, idealNorm_congr (fun R hR => (hH.2.1 R hR).symm)]
    exact hw'.1.2
  · rw [hnorm a ha, hnorm b hb]; exact hw'.2

theorem admissibleIdealPullbackToComponent : AdmissibleIdealPullbackToComponent.{u} p := admissibleIdealPullbackToComponent_of_imagePointNormalOffBoundary p (imagePointNormalOffBoundary p)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
