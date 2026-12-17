import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.NormalizedBlowupDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FiniteNormalization.FiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTowerGerm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SncStableIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RestrictedExponent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.Modifications
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CentersInNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundedNonarchAbsValue
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorUnit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncOfLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SeenMonomiallyUnitIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereCompactness
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereTopology
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.PrincipalizationOfFamilies
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Set
universe u

namespace StableIdealExistence

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.DominatingPoints

open Desingularization.LogResolution.Patching Desingularization.Patching Desingularization.Patching.UniformizationData Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness 

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable {V : PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F}

theorem faithfulSMul_cubeTowerField (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ) : FaithfulSMul k (T.Kf i) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K (T.Kf i)]
  exact (algebraMap K (T.Kf i)).injective.comp (FaithfulSMul.algebraMap_injective k K)

theorem isAdmissibleIdeal_of_isStableOnCube {J : IdealSheaf k (T.Kf 0)} (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T 0 J) : (T.X' 0).F.IsAdmissibleIdeal (T.X' 0).F.X J :=
  ⟨hJ.1, hJ.2.1, hJ.2.2.1⟩

theorem exists_isStableOnCube_isSeenMonomiallyAt (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms V tt B T) (hP : HasFamilyExtension (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeTowerGerm h) 0) (hM : ModelProperties k) (s₁ J : IdealSheaf k (T.Kf 0))
    (hs₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T 0 s₁) (hsnc : ∀ R ∈ normalizedBlowup (T.X' 0).F.X s₁, IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pulledBoundaryIdeal (T.X' 0)) R)
    (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T 0 J) :
    ∃ t : IdealSheaf k (T.Kf 0), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T 0 t ∧ ∀ w ∈ (T.X' 0).F.normSphere, IsSeenMonomiallyAt (T.X' 0).F t J w := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealExistence.faithfulSMul_cubeTowerField T 0
  have hW : (T.X' 0).F.IsBlowupModel (normalizedBlowup (T.X' 0).F.X s₁) := ⟨s₁, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealExistence.isAdmissibleIdeal_of_isStableOnCube hs₁, rfl⟩
  have hall : ∀ w : CubeNormSphere T 0, IsSeenMonomiallyAt (T.X' 0).F s₁ unitIdeal w.1 := by
    intro w
    obtain ⟨R, ⟨hR, hc⟩, -⟩ := hM.centre hW w.2.1
    exact (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms.isSeenMonomiallyAt_unitIdeal_iff _ s₁ w.2).2 ⟨R, ⟨hR, ⟨(hsnc R hR).1.choose⟩⟩, hc⟩
  let s₀ : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeTowerGerm h).Str 0 := ⟨s₁, hs₁⟩
  let I : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeTowerGerm h).LogFunctionIndex 0 := ⟨J, 1, hJ, le_rfl⟩
  have h3 : (univ : Set ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeTowerGerm h).L 0)) ⊆ Desingularization.Patching.UniformizationData.principalLocusQFunction s₀ (Desingularization.Patching.UniformizationData.QFunction.one (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeTowerGerm h) 0) := by
    intro w _
    have e : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm.seenMonomiallyLocus (V := V) (B := B) (T := T) s₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm.ratIdealOne h 0) = univ :=
      eq_univ_of_forall (fun w => hall w)
    have : w ∈ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeTowerGerm h).See s₀ ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeTowerGerm h).one 0) := by
      show w ∈ interior (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm.seenMonomiallyLocus s₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm.ratIdealOne h 0))
      rw [e, interior_univ]; exact mem_univ _
    exact Desingularization.Patching.UniformizationData.mem_seenLocusFun_one this
  obtain ⟨t₀, -, ⟨p1, -, -⟩, -⟩ := exists_principalization_of_finite_family hP (ι := PEmpty.{1}) univ (fun _ => ∅) (Desingularization.Patching.UniformizationData.QFunction.one (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeTowerGerm h) 0) 0 1 I
    s₀ (fun _ => s₀) ⟨isCompact_univ, fun _ _ => subset_univ _⟩ (fun l => l.elim) one_pos h3 (fun l => l.elim)
    (fun l => l.elim)
  refine ⟨t₀.1, t₀.2, fun w hw => ?_⟩
  have hi := p1 (mem_univ (⟨w, hw⟩ : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeTowerGerm h).L 0))
  let _ : TopologicalSpace {w : LocalSeminorm k (T.Kf 0) // w ∈ (T.X' 0).F.normSphere} := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeNormSphere.topology T 0
  have h2 : (⟨w, hw⟩ : CubeNormSphere T 0) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm.seenMonomiallyLocus (V := V) t₀ I := interior_subset hi
  exact h2

theorem existsSncStableIdealPrincipalizing_of_hasFamilyExtension (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms V tt B T) (hGV : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsGoodPerfectValuation k p κ tt V B) (hP : HasFamilyExtension (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeTowerGerm h) 0) (hM : ModelProperties k) (hPt : ValuativePointProperties k)
    (hN : NormalizedBlowupCalculus k) (hG2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.ExistsStableLogBlowupPrincipalizing V (T.X' 0).F (fun W J => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V tt (some B.N) (T.X' 0) W W J) κ tt) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.ExistsSncStableIdealPrincipalizing V tt T := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealExistence.faithfulSMul_cubeTowerField T 0
  intro s₁ J hs₁ hsnc hJ
  have hIs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsStableOnCube V tt B T 0 (idealMul J s₁) := h.stab_mul 0 _ _ hJ hs₁
  obtain ⟨t₀, ht₀, hPS⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealExistence.exists_isStableOnCube_isSeenMonomiallyAt h hP hM s₁ (idealMul J s₁) hs₁ hsnc hIs
  obtain ⟨s', m, hs', -, -, -, hop, hsncm, hprin, -⟩ := hG2 hGV.1 hGV.2.1 (hGV.2.2.2.2 0 (T.Kf 0) (T.X' 0)) t₀
    (idealMul J s₁) ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealExistence.isAdmissibleIdeal_of_isStableOnCube ht₀, ht₀⟩ ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealExistence.isAdmissibleIdeal_of_isStableOnCube hIs, hIs⟩
  have hW' : (T.X' 0).F.IsBlowupModel (normalizedBlowup (T.X' 0).F.X s') := ⟨s', hs'.1, rfl⟩
  obtain ⟨hW'V, -, -, hW'π, -, hW'U⟩ := hM.var hW'
  have key : ∀ R ∈ normalizedBlowup (T.X' 0).F.X s', IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pulledBoundaryIdeal (T.X' 0)) R ∧
      IsPrincipalAt (pullback (T.X' 0).F.X (idealMul J s₁)) R := by
    intro R hR
    by_cases h1 : (1 : T.Kf 0) ∈ pullback (T.X' 0).F.X (T.X' 0).F.π R
    · obtain ⟨hRX, h1X⟩ := (hW'U R).1 ⟨hR, h1⟩
      have e1 : (T.X' 0).F.π R = (R : Set (T.Kf 0)) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.eq_of_one_mem_of_isCoherentIdeal (T.X' 0).F.var (T.X' 0).F.idl hRX h1X
      have e2 : pullback (T.X' 0).F.X (T.X' 0).F.π R = (R : Set (T.Kf 0)) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.eq_of_one_mem_of_isCoherentIdeal hW'V hW'π.1 hR h1
      have hg : IsLogRegular (pullback (T.X' 0).F.X (T.X' 0).F.π) R := by
        have := (T.X' 0).F.reg R hRX h1X
        unfold IsLogRegular at this ⊢; rw [e2]; rw [e1] at this; exact this
      have hone : spanIn R {(1 : T.Kf 0)} = (R : Set (T.Kf 0)) :=
        Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_eq_of_one_mem (by simp) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_spanIn rfl)
      have hIQ := hM.pullbackIdealQuasiCoherent _ 0 (T.X' 0).F _ _ _ hW' (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isOpenSubspace_self hW'V) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealExistence.isAdmissibleIdeal_of_isStableOnCube hIs)
      have hI1 : (1 : T.Kf 0) ∈ pullback (T.X' 0).F.X (idealMul J s₁) R := by
        obtain ⟨-, n, hn⟩ := hIQ.2.2 R hR h1
        rw [one_pow, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_eq_of_isCoherentIdeal hW'V hIQ.1 hR] at hn; exact hn
      refine ⟨⟨LogRegularLocus.isSncAt_of_isLogRegular_of_one_mem_radicalIn hg ⟨R.one_mem, 0, by rw [pow_zero]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_spanIn h1⟩, 1, ?_⟩,
        1, ?_⟩
      · exact e2.trans hone.symm
      · rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.eq_of_one_mem_of_isCoherentIdeal hW'V hIQ.1 hR hI1, hone]
    · obtain ⟨w, hwL, -, hc⟩ := (hM.surj hW' hR).2 h1
      obtain ⟨R₀, ⟨hR₀, hg⟩, hc₀, rest⟩ := hPS w hwL
      obtain ⟨R', hR', hc', hpr⟩ := hprin w hwL ⟨R₀, hR₀, hg, hc₀, rest⟩
      have e := hPt.cen_uniq hW'V (hop.1 hR') hR hc' hc
      subst e
      exact ⟨hsncm R' hR', hpr⟩
  have hPt' : ∀ R ∈ normalizedBlowup (T.X' 0).F.X s', IsChartPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_isNormalAffineChart_of_mem hW'V hR
    exact ⟨A, hA, hRA⟩
  have hov : LiesOver (normalizedBlowup (T.X' 0).F.X s') (T.X' 0).F.X := fun R hR => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_dominates_mem_space_of_isBlowupModel hM hW' hR
  have hOI : LiesOver (normalizedBlowup (T.X' 0).F.X s') (normalizedBlowup (T.X' 0).F.X (idealMul J s₁)) :=
    (hN.over_iff (T.X' 0).F.var (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealExistence.isAdmissibleIdeal_of_isStableOnCube hIs).1 hPt' hov).1 (fun R hR => (key R hR).2)
  obtain ⟨e1, e2⟩ := hN.mul (T.X' 0).F.var (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealExistence.isAdmissibleIdeal_of_isStableOnCube hJ).1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealExistence.isAdmissibleIdeal_of_isStableOnCube hs₁).1
  obtain ⟨e3, -⟩ := hN.mul (T.X' 0).F.var (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealExistence.isAdmissibleIdeal_of_isStableOnCube hs₁).1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealExistence.isAdmissibleIdeal_of_isStableOnCube hJ).1
  have hLiesOver : LiesOver (normalizedBlowup (T.X' 0).F.X s') (normalizedBlowup (T.X' 0).F.X J) := fun R hR => by
    obtain ⟨R₁, h1, d1⟩ := hOI R hR
    rw [e1] at h1
    obtain ⟨R₂, h2, d2⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.DominatingPoints.exists_dominates_of_mem_normalizedBlowup h1
    exact ⟨R₂, h2, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.dominates_trans d1 d2⟩
  have hJp := (hN.over_iff (T.X' 0).F.var (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealExistence.isAdmissibleIdeal_of_isStableOnCube hJ).1 hPt' hov).2 hLiesOver
  refine ⟨s', hs'.2, fun R hR => ⟨(key R hR).1, hJp R hR⟩, fun R hR => ?_⟩
  obtain ⟨R₁, h1, d1⟩ := hOI R hR
  rw [e2, e3] at h1
  obtain ⟨R₂, h2, d2⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.DominatingPoints.exists_dominates_of_mem_normalizedBlowup h1
  exact ⟨R₂, h2, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.dominates_trans d1 d2⟩

end

end StableIdealExistence

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem normalizationFinite_of_frobeniusLiftBase (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red _ _ s t φ hB)

theorem existsSncStableIdealPrincipalizingOnAllBases_of_family (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermHasFamilyExtension Λ p κ red s t φ)
    (hG2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O]
      [CharP O p] [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
      (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms V t B T → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsGoodPerfectValuation Λ p κ t V B → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase Λ p t B →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.ExistsStableLogBlowupPrincipalizing V (T.X' 0).F (fun W J => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t (some B.N) (T.X' 0) W W J) κ t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.ExistsSncStableIdealPrincipalizingOnAllBases Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ V B T h hGV hOK
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableIdealExistence.existsSncStableIdealPrincipalizing_of_hasFamilyExtension h hGV (hP hB K O V B T h hGV hOK 0) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.modelProperties_of_frobeniusLiftBase (normalizationFinite_of_frobeniusLiftBase Λ p κ red s t φ hB) hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.valuativePointProperties_of_frobeniusLiftBase hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.normalizedBlowupCalculus_of_frobeniusLiftBase (normalizationFinite_of_frobeniusLiftBase Λ p κ red s t φ hB) hB) (hG2 hB K O V B T h hGV hOK)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
