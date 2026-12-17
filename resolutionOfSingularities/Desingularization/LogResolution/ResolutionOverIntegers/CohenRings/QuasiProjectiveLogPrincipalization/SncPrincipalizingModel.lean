import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.MonomiallyBoundedLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NonSimplicialStratumRemoval
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarSubdivisionMultiplicity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogResolutionOfToricResolution
import Desingularization.CommutativeAlgebra.NonzeroBoxPoint
import Desingularization.CommutativeAlgebra.StarSubdivisionIndex
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

namespace SncPrincipalizingModel
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness

theorem existsSncPrincipalizingModel_of_isPrincipalAt_boundaryIdeal {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {m : ℕ} {t : Fin m → Λ}
    (hM : ModelProperties Λ) (hP : ValuativePointProperties Λ) (hTR : ToricResolutionOfPrincipalBoundary Λ t) (hMonomialHullIsCoherentMonomial : MonomialHullIsCoherentMonomial Λ) (hLR : ExistsSncLogResolution Λ t) (hPRIN : PrincipalOfNormPowEqMonomial Λ)
    (F : EquivariantBoundaryVariety Λ K 0) (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) : ExistsSncPrincipalizingModel F := by
  intro s J hJ hPS
  have hWs : F.IsBlowupModel (normalizedBlowup F.X s.1) := ⟨s.1, s.2, rfl⟩
  obtain ⟨hWsV, hWsI, -, hWsπ, -, -⟩ := hM.var hWs
  have hgood := isLogRegular_pullback_of_isMonomiallyBoundedAt hM hP hPS
  obtain ⟨m, hmI, hmM, hmS, -, hmInv⟩ := hTR K 0 F hsc _ _ hWs (isOpenSubspace_self hWsV)
    (fun R hR => ⟨hgood R hR, exists_pullback_eq_spanIn_singleton hM hP hπ hWs hR⟩)
  have hQm : F.IsAdmissibleIdeal (normalizedBlowup F.X s.1) m := ⟨hmI, hmInv hWsI, isCosupportedIn_of_isMonomialIdealAt hWsV hmI hmM⟩
  have hV1 : F.IsBlowupModel (normalizedBlowup (normalizedBlowup F.X s.1) m) := hM.isModel_blowup hWs hQm
  obtain ⟨hV1V, hV1I, -, hV1π, -, -⟩ := hM.var hV1
  have hIQ : F.IsAdmissibleIdeal (normalizedBlowup (normalizedBlowup F.X s.1) m) (pullback F.X J) := hM.pullbackIdealQuasiCoherent K 0 F _ _ J hV1 (isOpenSubspace_self hV1V) hJ
  have hsnc1 : ∀ R ∈ normalizedBlowup (normalizedBlowup F.X s.1) m, IsSncAt (pullback F.X F.π) R := fun R hR => (hmS R hR).1
  obtain ⟨hM1, hM2, -, hM4, hM5⟩ :=
    hMonomialHullIsCoherentMonomial K 0 F _ _ (pullback F.X J) hV1 (isOpenSubspace_self hV1V) hsnc1 hIQ.1 hIQ.2.2
  have hπmono1 : ∀ R ∈ normalizedBlowup (normalizedBlowup F.X s.1) m, IsMonomialIdealAt (pullback F.X F.π) (pullback F.X F.π) R := fun R hR =>
    let ⟨_, hg⟩ := (hmS R hR).2
    isMonomialIdealAt_self (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal hV1V hV1π.1 hR) (exists_mem_ne_zero_of_isCoherentIdeal hV1V hV1π.1 hR) hg
  obtain ⟨m', hm'I, hm'M, hm'S, hm'P, -, hm'Inv⟩ :=
    hLR K 0 F hsc _ _ _ hV1 (isOpenSubspace_self hV1V) hsnc1 hM2 (fun R hR => (hM4 R hR).1)
  have hQm' : F.IsAdmissibleIdeal (normalizedBlowup (normalizedBlowup F.X s.1) m) m' :=
    ⟨hm'I, hm'Inv hV1I (hM5 hV1I hIQ.2.1), isCosupportedIn_of_isMonomialIdealAt hV1V hm'I hm'M⟩
  have hV2 : F.IsBlowupModel (normalizedBlowup (normalizedBlowup (normalizedBlowup F.X s.1) m) m') := hM.isModel_blowup hV1 hQm'
  obtain ⟨J', hJ', hV2eq⟩ := id hV2
  obtain ⟨hV2V, -, -, -, -, -⟩ := hM.var hV2
  refine ⟨J', hJ', fun R2 hR2 => ?_⟩
  rw [← hV2eq] at hR2
  have hO21 : LiesOver (normalizedBlowup (normalizedBlowup (normalizedBlowup F.X s.1) m) m') (normalizedBlowup (normalizedBlowup F.X s.1) m) := by
    rintro R' ⟨R, hR, -, -, -, -, -, -, hd⟩; exact ⟨R, hR, hd⟩
  refine ⟨fun _ => ⟨(hm'S R2 hR2).1, hm'P hπmono1 R2 hR2⟩, ?_⟩
  have hIQ2 : F.IsAdmissibleIdeal (normalizedBlowup (normalizedBlowup (normalizedBlowup F.X s.1) m) m') (pullback F.X J) :=
    hM.pullbackIdealQuasiCoherent K 0 F _ _ J hV2 (isOpenSubspace_self hV2V) hJ
  by_cases h1 : (1 : K) ∈ pullback F.X F.π R2
  · have h1J : (1 : K) ∈ pullback F.X J R2 := by
      obtain ⟨-, n, hn⟩ := hIQ2.2.2 R2 hR2 h1
      rw [one_pow, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_eq_of_isCoherentIdeal hV2V hIQ2.1 hR2] at hn; exact hn
    refine ⟨1, ?_⟩
    rw [eq_of_one_mem_of_isCoherentIdeal hV2V hIQ2.1 hR2 h1J,
      spanIn_eq_of_one_mem (Set.singleton_subset_iff.2 R2.one_mem) (subset_spanIn (Set.mem_singleton 1))]
  · obtain ⟨g, hg⟩ := (hm'S R2 hR2).2
    obtain ⟨R1, hR1, hd21⟩ := hO21 R2 hR2
    obtain ⟨hgR, hg0⟩ := mem_and_ne_zero_of_pullback_eq_spanIn_singleton hV1V hM2 hR1 hd21 hg
    have hO1s : ∀ R1 ∈ normalizedBlowup (normalizedBlowup F.X s.1) m, ∃ R ∈ normalizedBlowup F.X s.1, Dominates R1 R := by
      rintro R' ⟨R, hR, -, -, -, -, -, -, hd⟩; exact ⟨R, hR, hd⟩
    have hnorm := idealNorm_pullback_eq_apply_generator hM hP hπ hJ hPS hV1 hV2 hO21 hsnc1 hO1s hM2 hIQ.1 (fun R hR => (hM4 R hR).2)
      hM1 hR2 h1 hg hgR
    obtain ⟨T, hTf, -, -, hTeq⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hV2V hIQ2.1 hR2
    obtain ⟨hP1, hP2⟩ := hPRIN K 0 F _ _ (pullback F.X J) R2 g 1 hV2 (isOpenSubspace_self hV2V) hR2 hIQ2.1 hIQ2.2.2 hgR hg0
      one_pos hnorm
    obtain ⟨g', hg'T, hu⟩ := hP1 T hTf hTeq
    exact ⟨g', hP2 g' (hTeq ▸ subset_spanIn hg'T) hu⟩

end SncPrincipalizingModel

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem monomialHullIsCoherentMonomial_of_normalizationFinite (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) : MonomialHullIsCoherentMonomial Λ :=
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase; haveI := hB.isDomain
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialHullIsCoherentMonomial_of_monomialIdealInvariant (k := Λ) (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (modelProperties_of_frobeniusLiftBase hNF hB) (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB)
    (BlowupFoundationsOfFrobeniusLift.monomialIdealIntersectColonPrime Λ hB) (BlowupFoundationsOfFrobeniusLift.monomialExpansionMinimalExponents Λ hB) (BlowupFoundationsOfFrobeniusLift.monomialIdealInvariant Λ hB)

theorem principalOfNormPowEqMonomial_of_normalizationFinite (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) : PrincipalOfNormPowEqMonomial Λ :=
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase; haveI := hB.isDomain
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.principalOfNormPowEqMonomial (k := Λ) (modelProperties_of_frobeniusLiftBase hNF hB) (BlowupFoundationsOfFrobeniusLift.valuativeCriterion Λ hB) (BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB)

theorem sncPrincipalizingModelsExist_of_toricClosingProperties (hNF : NormalizationFinite Λ) (hT : ToricClosingProperties Λ t) : SncPrincipalizingModelsExist Λ p κ red s t φ := by
  intro hB K _ _ _ F hX
  exact SncPrincipalizingModel.existsSncPrincipalizingModel_of_isPrincipalAt_boundaryIdeal (modelProperties_of_frobeniusLiftBase hNF hB) (valuativePointProperties_of_frobeniusLiftBase hB) hT.exists_monomial_admissibleIdeal (monomialHullIsCoherentMonomial_of_normalizationFinite Λ p κ red s t φ hNF hB)
    hT.exists_snc_logResolution (principalOfNormPowEqMonomial_of_normalizationFinite Λ p κ red s t φ hNF hB) F.toEquivariantBoundaryVariety F.algebraMap_mem_boundaryIdeal hX.2
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
