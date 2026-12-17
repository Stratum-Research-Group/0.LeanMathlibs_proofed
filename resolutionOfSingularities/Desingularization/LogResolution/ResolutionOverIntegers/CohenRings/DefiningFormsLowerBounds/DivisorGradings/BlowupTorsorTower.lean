import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RadiusTorsorTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealProductsAndPowers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LaurentAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullAndTubeAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BlowupTorsorTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses)
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower (exists_radiusTorsorFrame_of_isPrincipalAt radiusTorsorHypotheses_of_isPrincipalAt comap_refl)
universe u

structure TowerLevel (k : Type u) [CommRing k] {m : ℕ} (t : Fin m → k) (j : ℕ) where
  K : Type u
  [instField : Field K]
  [instAlgebra : Algebra k K]
  [faith : FaithfulSMul k K]
  F : EquivariantBoundaryVariety k K j
  exists_eq_span_singleton_of_isGenericTranslate : ∀ R ∈ F.X, IsPrincipalAt F.π R
  boundaryContainsParameters : BoundaryContainsParameters F t

attribute [instance] TowerLevel.instField TowerLevel.instAlgebra TowerLevel.faith

section
variable {k : Type u} [CommRing k] {m : ℕ} {t : Fin m → k}

theorem algebraMap_mem_pullback_of_mem_normalizedBlowup {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j) (h : BoundaryContainsParameters F t) :
    ∀ R' ∈ normalizedBlowup F.X F.π, ∀ i, algebraMap k K (t i) ∈ pullback F.X F.π R' := by
  intro R' hR' i
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := hR'
  exact Submodule.subset_span ⟨R, hR, hdom, h R hR i⟩

theorem boundaryContainsParameters_of_isRadiusTorsorFrame (hB : ChartAxioms k) {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
    [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] {j : ℕ} (F : EquivariantBoundaryVariety k K j)
    (h : BoundaryContainsParameters F t) {N D : IdealSheaf k K} {r : ℕ} {T : K'} {F' : EquivariantBoundaryVariety k K' (j + 1)} (hT : IsRadiusTorsorFrame F F.X N D r T F') :
    BoundaryContainsParameters F' t := by
  intro R' hR' i
  obtain ⟨-, -, hX, hπ, -⟩ := hT
  rw [hπ R' hR']
  have hR'2 := hR'
  rw [hX] at hR'2
  obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, hRs⟩ := hR'2
  have hloc : IsLocalSubalgebra R' := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.isLocalSubalgebra_of_mem F'.var hR'
  have hle : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radiusTorsorChart A m₁ m₂ r T ≤ R' := by
    obtain ⟨q, -, rfl⟩ := hRs
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hup : mapToExtensionField (K' := K') A ≤ R' :=
    le_trans (le_trans (fun x hx => Algebra.subset_adjoin (Or.inl hx)) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BlowupBlowupEqBlowupMul.le_normalization _)) hle
  have hAd : A ≤ comapBase R' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExtensionFieldIdeal.le_comapBase_of_mapToExtensionField_le hup
  obtain ⟨R0, hR0d, -⟩ := hB.centre (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin.isLocalSubalgebra_comapBase hloc) hAd
  obtain ⟨hR0, hdom⟩ := hR0d
  have hR0X : R0 ∈ F.X := hRadiusTorsorChartData.2.2.1 hR0
  have hmem : algebraMap k K (t i) ∈ pullback F.X F.π R0 :=
    Submodule.subset_span ⟨R0, hR0X, ⟨le_rfl, subset_rfl⟩, h R0 hR0X i⟩
  refine Submodule.subset_span ⟨algebraMap k K (t i), ⟨R0, hR0X, hdom, hmem⟩, ?_⟩
  exact (IsScalarTower.algebraMap_apply k K K' (t i)).symm

noncomputable def TowerLevel.nextLevel (hI : IdealSheafProperties k) (hM : ModelProperties k) (hB : ChartAxioms k) (hV : VarietyProperties k) (hR : ExistsRadiusTorsorFrame k)
    {r : ℕ} (hr : 0 < r) {j : ℕ} (L : TowerLevel k t j) : TowerLevel k t (j + 1) where
  K := RatFunc L.K
  faith := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.faithfulSMul_extensionField (K := L.K)
  F := Classical.choose (exists_radiusTorsorFrame_of_isPrincipalAt hI hM hB hV hR L.F L.exists_eq_span_singleton_of_isGenericTranslate hr)
  exists_eq_span_singleton_of_isGenericTranslate := (Classical.choose_spec (exists_radiusTorsorFrame_of_isPrincipalAt hI hM hB hV hR L.F L.exists_eq_span_singleton_of_isGenericTranslate hr)).2
  boundaryContainsParameters := by
    haveI : FaithfulSMul k (RatFunc L.K) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.faithfulSMul_extensionField (K := L.K)
    exact boundaryContainsParameters_of_isRadiusTorsorFrame hB L.F L.boundaryContainsParameters (Classical.choose_spec (exists_radiusTorsorFrame_of_isPrincipalAt hI hM hB hV hR L.F L.exists_eq_span_singleton_of_isGenericTranslate hr)).1

noncomputable def levelZero (hI : IdealSheafProperties k) (hM : ModelProperties k) (hN : NormalizedBlowupIsVariety k) {p e : ℕ} (S : EmbeddedPointData k p e t) : TowerLevel k t 0 where
  K := S.K
  F := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower.normalizedBlowupFrame hI hM S.F
  exists_eq_span_singleton_of_isGenericTranslate := fun R hR => (hN S.K 0 S.F S.F.X S.F.π S.F.var S.F.inv S.F.idl S.F.πinv).2.2.1 R hR
  boundaryContainsParameters := fun R hR i => algebraMap_mem_pullback_of_mem_normalizedBlowup S.F S.boundaryContainsParameters R hR i

noncomputable def level (hI : IdealSheafProperties k) (hM : ModelProperties k) (hB : ChartAxioms k) (hV : VarietyProperties k) (hR : ExistsRadiusTorsorFrame k)
    (hN : NormalizedBlowupIsVariety k) {p e : ℕ} (S : EmbeddedPointData k p e t) {r : ℕ} (hr : 0 < r) : (i : ℕ) → TowerLevel k t i
  | 0 => levelZero hI hM hN S
  | i + 1 => (level hI hM hB hV hR hN S hr i).nextLevel hI hM hB hV hR hr

theorem mem_normalizedBlowup_iff_comap_refl {p e : ℕ} (S : EmbeddedPointData k p e t) (R : Subalgebra k S.K) :
    R ∈ normalizedBlowup S.F.X S.F.π ↔ R.comap (AlgEquiv.refl : S.K ≃ₐ[k] S.K).toAlgHom ∈ normalizedBlowup S.F.X S.F.π := by
  rw [comap_refl]

theorem pullback_eq_image_pullback_comap_refl {p e : ℕ} (S : EmbeddedPointData k p e t) (R : Subalgebra k S.K) :
    pullback S.F.X S.F.π R = (fun f => (AlgEquiv.refl : S.K ≃ₐ[k] S.K) f) ''
      pullback S.F.X S.F.π (R.comap (AlgEquiv.refl : S.K ≃ₐ[k] S.K).toAlgHom) := by
  rw [comap_refl]; simp

theorem radiusExponent_pos {p e : ℕ} (S : EmbeddedPointData k p e t) : 0 < S.radiusExponent := Nat.succ_pos _

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BlowupTorsorTower

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BlowupTorsorTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses)
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower (radiusTorsorHypotheses_of_isPrincipalAt isOpenSubspace_self comap_refl)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {m : ℕ} {t : Fin m → k}

theorem exists_isRadiusTorsorFrame_ratFunc_isPrincipalAt (hI : IdealSheafProperties k) (hM : ModelProperties k) (hB : ChartAxioms k) (hV : VarietyProperties k) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame k t) {j : ℕ}
    (F : EquivariantBoundaryVariety k K j) (hsc : BoundaryContainsParameters F t) (hP : ∀ R ∈ F.X, IsPrincipalAt F.π R) {r : ℕ} (hr : 0 < r) :
    ∃ F' : EquivariantBoundaryVariety k (RatFunc K) (j + 1), IsRadiusTorsorFrame F F.X F.π unitIdeal r (RatFunc.X : RatFunc K) F' ∧
      ∀ R' ∈ F'.X, IsPrincipalAt F'.π R' := by
  have h := radiusTorsorHypotheses_of_isPrincipalAt hI hV F hP
  obtain ⟨F', hX, hπ, hp, hg, hT, hu, -, -⟩ := hR K j F hsc F.X F.X F.π unitIdeal r (hM.self F).1 (isOpenSubspace_self hV F.var)
    ⟨⊤, hV.top F.var⟩ F.inv hr h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 (RatFunc K) RatFunc.X
    RatFunc.transcendental_X RatFunc.adjoin_X
  refine ⟨F', ⟨RatFunc.transcendental_X, RatFunc.adjoin_X, hX, hπ, hp, hg, hT,
    fun A m₁ m₂ hd => (hu A m₁ m₂ hd).1⟩, ?_⟩
  intro R' hR'
  have hR'2 := hR'
  rw [hX] at hR'2
  obtain ⟨A, m₁, m₂, hd, hRA⟩ := hR'2
  obtain ⟨-, -, hAX, -, -, -, -, hgen⟩ := hd
  have : FaithfulSMul k (RatFunc K) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.faithfulSMul_extensionField (K := K)
  have hloc : IsLocalSubalgebra R' := (hB.spec_iff.1 hRA).1
  have hle : mapToExtensionField (K' := RatFunc K) A ≤ R' := by
    refine le_trans ?_ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.le_of_mem_spec hRA)
    refine le_trans ?_ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.le_normalization _)
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hS : ∀ R ∈ spec A, pullback F.X F.π R = spanIn R {m₁} := fun R hRs => by
    rw [hI.pull_self F.var F.idl (hAX hRs)]; exact (hgen R hRs).1
  refine ⟨algebraMap K (RatFunc K) m₁, ?_⟩
  rw [hπ R' hR', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExtensionFieldIdeal.pullToExtension_eq_spanIn_image hB hV F.var hAX hS hloc hle, Set.image_singleton]

end

section
variable {k : Type u} [CommRing k] {m : ℕ} {t : Fin m → k}

noncomputable def TowerLevel.nextLevelOfParameters (hI : IdealSheafProperties k) (hM : ModelProperties k) (hB : ChartAxioms k) (hV : VarietyProperties k)
    (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame k t) {r : ℕ} (hr : 0 < r) {j : ℕ} (L : TowerLevel k t j) : TowerLevel k t (j + 1) where
  K := RatFunc L.K
  faith := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.faithfulSMul_extensionField (K := L.K)
  F := Classical.choose (exists_isRadiusTorsorFrame_ratFunc_isPrincipalAt hI hM hB hV hR L.F L.boundaryContainsParameters L.exists_eq_span_singleton_of_isGenericTranslate hr)
  exists_eq_span_singleton_of_isGenericTranslate := (Classical.choose_spec (exists_isRadiusTorsorFrame_ratFunc_isPrincipalAt hI hM hB hV hR L.F L.boundaryContainsParameters L.exists_eq_span_singleton_of_isGenericTranslate hr)).2
  boundaryContainsParameters := by
    haveI : FaithfulSMul k (RatFunc L.K) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.faithfulSMul_extensionField (K := L.K)
    exact boundaryContainsParameters_of_isRadiusTorsorFrame hB L.F L.boundaryContainsParameters (Classical.choose_spec (exists_isRadiusTorsorFrame_ratFunc_isPrincipalAt hI hM hB hV hR L.F L.boundaryContainsParameters L.exists_eq_span_singleton_of_isGenericTranslate hr)).1

noncomputable def levelOfParameters (hI : IdealSheafProperties k) (hM : ModelProperties k) (hB : ChartAxioms k) (hV : VarietyProperties k) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame k t)
    (hN : NormalizedBlowupIsVariety k) {p e : ℕ} (S : EmbeddedPointData k p e t) {r : ℕ} (hr : 0 < r) : (i : ℕ) → TowerLevel k t i
  | 0 => levelZero hI hM hN S
  | i + 1 => (levelOfParameters hI hM hB hV hR hN S hr i).nextLevelOfParameters hI hM hB hV hR hr

noncomputable def blowupTorsorTowerOfParameters (hI : IdealSheafProperties k) (hM : ModelProperties k) (hB : ChartAxioms k) (hV : VarietyProperties k) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame k t)
    (hN : NormalizedBlowupIsVariety k) {p e : ℕ} (S : EmbeddedPointData k p e t) : BlowupTorsorTower S where
  KT i := (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).K
  instField i := (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).instField
  instAlgebra i := (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).instAlgebra
  faith i := (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).faith
  instAlgebraSucc i := (inferInstance : Algebra (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).K
    (RatFunc (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).K))
  tow i := (inferInstance : IsScalarTower k (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).K
    (RatFunc (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).K))
  base := AlgEquiv.refl
  FX i := (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).F
  pts0 := mem_normalizedBlowup_iff_comap_refl S
  π0 R _ := pullback_eq_image_pullback_comap_refl S R
  p0 := rfl
  T i := (RatFunc.X : RatFunc (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).K)
  isRadiusTorsorFrame i := (Classical.choose_spec (exists_isRadiusTorsorFrame_ratFunc_isPrincipalAt hI hM hB hV hR (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).F
    (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).boundaryContainsParameters (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).exists_eq_span_singleton_of_isGenericTranslate (radiusExponent_pos S))).1
  hyp i := radiusTorsorHypotheses_of_isPrincipalAt hI hV _ (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).exists_eq_span_singleton_of_isGenericTranslate
  boundaryContainsParameters i := (levelOfParameters hI hM hB hV hR hN S (radiusExponent_pos S) i).boundaryContainsParameters

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BlowupTorsorTower

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem existsBlowupTorsorTower_of_chartAxioms_parameterTorsor (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame Λ t)
    (hN : NormalizedBlowupIsVariety Λ) : ExistsBlowupTorsorTower Λ p κ red s t φ :=
  fun _ S => ⟨BlowupTorsorTower.blowupTorsorTowerOfParameters hI hM hB hV hR hN S⟩

theorem existsBlowupTorsorTower_of_frobeniusLiftBase_parameterTorsor (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame Λ t) :
    ExistsBlowupTorsorTower Λ p κ red s t φ :=
  existsBlowupTorsorTower_of_chartAxioms_parameterTorsor Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) hR (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hB hFN)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
