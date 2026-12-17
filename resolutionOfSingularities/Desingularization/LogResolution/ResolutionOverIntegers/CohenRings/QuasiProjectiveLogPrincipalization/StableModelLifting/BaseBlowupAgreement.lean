import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.LocalSncPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.ZeroNormSphere
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.LogRegularTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u

namespace PrincipalLocusInBlowup
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_normalizedBlowup_openSubspace_of_isPrincipalAt (hMd : ModelProperties k) (hId : IdealSheafProperties k) (hNb : NormalizedBlowupProperties k) (hNormalizedBlowupCalculus : NormalizedBlowupCalculus k) (hPt : ValuativePointProperties k) {F : EquivariantBoundaryVariety k K 0} {s t : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (ht : F.IsAdmissibleIdeal F.X t)
    {B₀ : PointSpace k K} (hB : IsOpenSubspace B₀ (normalizedBlowup F.X s)) {w : LocalSeminorm k K} {R R₁ : Subalgebra k K}
    (hR : R ∈ normalizedBlowup F.X t) (hP : IsPrincipalAt (pullback F.X s) R) (hc : w.IsCentredAt R)
    (hR₁ : R₁ ∈ B₀) (hc₁ : w.IsCentredAt R₁) : R ∈ normalizedBlowup B₀ (pullback F.X t) := by
  have hM := hMd
  have hWs := hM.var (F := F) ⟨s, hs, rfl⟩
  have hWt := hM.var (F := F) ⟨t, ht, rfl⟩
  have hJ : IsCoherentIdeal (normalizedBlowup F.X s) (pullback F.X t) :=
    (hId.pull_idl F.var (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isOpenSubspace_self hWs.1) hWs.2.2.1.1 ht.1).1
  have hI : IsCoherentIdeal (normalizedBlowup F.X t) (pullback F.X s) :=
    (hId.pull_idl F.var (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isOpenSubspace_self hWt.1) hWt.2.2.1.1 hs.1).1
  rw [(hNb.res hWs.1 hJ hB).1]
  have hm := hNormalizedBlowupCalculus.mul F.var hs.1 ht.1
  have hm' := hNormalizedBlowupCalculus.mul F.var ht.1 hs.1
  have hRW : R ∈ normalizedBlowup (normalizedBlowup F.X s) (pullback F.X t) := by
    rw [← hm.1, hm.2, hm'.1, hNb.of_princ hWt.1 hI hR]
    exact hP
  refine ⟨hRW, R₁, hR₁, ?_⟩
  obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd⟩ := hRW
  have e := hPt.cen_uniq hWs.1 hR₂ (hB.1 hR₁) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates hc hd) hc₁
  rw [← e]; exact hd

end PrincipalLocusInBlowup

variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}

theorem existsModelAgreeingWithBaseBlowup_of_uniformLocalSnc (hNF : NormalizationFinite k) (hSL : UniformLocalSncPrincipalization k p κ red s t φ) : ExistsModelAgreeingWithBaseBlowup k p κ red s t φ := by
  intro hB K _ _ _ F h hP hM hFX t s'
  let _ := NormSphere.topology F.toEquivariantBoundaryVariety
  obtain ⟨t'', V, -, hVo, hVR, hVw⟩ := hSL hB K F hFX h t s'.1 s'.2
  refine ⟨t'', ?_, ?_⟩
  · show interior {w | IsMonomiallyBoundedAt t s'.1 w} ⊆ interior {w | IsMonomiallyBoundedAt t'' t.1 w} ∩ interior {w | IsMonomiallyBoundedAt t t''.1 w}
    intro w hw
    exact ⟨interior_mono (fun w' hw' => (hVw w' hw').2.1) hw, interior_mono (fun w' hw' => (hVw w' hw').2.2) hw⟩
  · intro b hBI u w hwu hw
    have hw' : w ∈ interior {w | IsMonomiallyBoundedAt t s'.1 w} := hw
    have hps : IsMonomiallyBoundedAt t s'.1 w := interior_subset (s := {w | IsMonomiallyBoundedAt t s'.1 w}) hw'
    obtain ⟨⟨R, hRV, hc⟩, -, -⟩ := hVw w hps
    obtain ⟨R₁, hR₁, -, hc₁⟩ := ZeroRadiusTube.exists_isCentredAt_zero_of_mem_normSphere b u.2
    have hc' : (restrictToSubfield (K := K) u.1).IsCentredAt R := by rw [← show w.1 = restrictToSubfield u.1 from hwu]; exact hc
    have hRn : R ∈ normalizedBlowup F.X t''.1 := hVo.1 hRV
    have key : R ∈ normalizedBlowup b.B.F.X (pullback F.X t''.1) :=
      PrincipalLocusInBlowup.mem_normalizedBlowup_openSubspace_of_isPrincipalAt (modelProperties_of_frobeniusLiftBase hNF hB) (idealSheafProperties_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB) (normalizedBlowupCalculus_of_frobeniusLiftBase hNF hB) (valuativePointProperties_of_frobeniusLiftBase hB) s'.2 t''.2 hBI.2.1 hRn (hVR R hRV).2.1 hc' hR₁ hc₁
    have hb := b.T.base_bij
    have : FaithfulSMul k (b.T.Kf 0) := (faithfulSMul_iff_algebraMap_injective k _).2 (by
      rw [IsScalarTower.algebraMap_eq k K (b.T.Kf 0)]
      exact (algebraMap K (b.T.Kf 0)).injective.comp (FaithfulSMul.algebraMap_injective k K))
    refine ⟨R, hRn, hc', ?_, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.restrictToSubfield_isCentredAt_iff.1 hc'⟩
    rw [b.T.base_X]
    have e : normalizedBlowup ((fun A => mapToExtensionField (K' := b.T.Kf 0) A) '' b.B.F.X) (pullToExtension (K' := b.T.Kf 0) F.X t''.1) =
        normalizedBlowup ((fun A => mapToExtensionField (K' := b.T.Kf 0) A) '' b.B.F.X) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.mapIdealSheaf (pullback F.X t''.1)) := by
      apply (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB).congr
      rintro _ ⟨R', -, rfl⟩
      rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.pullToExtension_mapToExtensionField, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.mapIdealSheaf_apply_mapToExtensionField]
    rw [e, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.normalizedBlowup_mapIdealSheaf hb]
    exact ⟨R, key, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
