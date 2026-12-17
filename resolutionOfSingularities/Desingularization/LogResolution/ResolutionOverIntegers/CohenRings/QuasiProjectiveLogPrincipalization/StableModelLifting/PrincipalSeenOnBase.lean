import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.BaseNormSphere
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u

namespace SpanIn
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem radicalIn_spanIn (R : Subalgebra k K) (S : Set K) : radicalIn R (spanIn R S) = radicalIn R S := by
  unfold radicalIn
  rw [spanIn_spanIn]

theorem eq_zero_of_mem_spanIn_zero (R : Subalgebra k K) {f : K} (h : f ∈ spanIn R {(0 : K)}) : f = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  rw [← hc, smul_zero]

end SpanIn

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}

theorem unitIdealSeenOnBase_of_normalizationFinite (hNF : NormalizationFinite k) : UnitIdealSeenOnBase k p κ red s t φ := by
  intro hB K _ _ _ F _ _ _ _ b I _ u
  have : FaithfulSMul k (b.T.Kf 0) := (faithfulSMul_iff_algebraMap_injective k _).2 (by
    rw [IsScalarTower.algebraMap_eq k K (b.T.Kf 0)]
    exact (algebraMap K (b.T.Kf 0)).injective.comp (FaithfulSMul.algebraMap_injective k K))
  obtain ⟨R, hR, hc⟩ := u.2.1.2.2
  have hone : IsCoherentIdeal (b.T.X' 0).F.X unitIdeal :=
    ((idealSheafProperties_of_frobeniusLiftBase hB).ops (b.T.X' 0).F.idl (b.T.X' 0).F.idl).2.2.2.2
  have hps : pullback (b.T.X' 0).F.X (b.T.X' 0).F.π R = (b.T.X' 0).F.π R :=
    (idealSheafProperties_of_frobeniusLiftBase hB).pull_self (b.T.X' 0).F.var (b.T.X' 0).F.idl hR
  have hpo : pullback (b.T.X' 0).F.X unitIdeal R = unitIdeal R :=
    (idealSheafProperties_of_frobeniusLiftBase hB).pull_self (b.T.X' 0).F.var hone hR
  refine ⟨R, ⟨?_, ?_⟩, hc, {1}, ?_, ?_, ?_⟩
  · rw [(normalizedBlowupProperties_of_frobeniusLiftBase hNF hB).of_princ (b.T.X' 0).F.var hone hR]
    exact ⟨1, (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.NormSphereCongruence.spanIn_one _).symm⟩
  · unfold IsLogRegular
    rw [hps]
    exact (b.T.X' 0).good R hR
  · rw [Finset.coe_singleton, Set.singleton_subset_iff]
    refine ⟨R.one_mem, one_ne_zero, ?_⟩
    rw [hps]
    intro f hf
    have hfR := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal (b.T.X' 0).F.var (b.T.X' 0).F.idl hR hf
    exact ⟨hfR, 1, by rw [pow_one, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.NormSphereCongruence.spanIn_one]; exact hfR⟩
  · rw [Finset.coe_singleton, hpo, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.NormSphereCongruence.spanIn_one]
    exact subset_rfl
  · intro m hm
    rw [Finset.mem_singleton] at hm
    subst hm
    rw [u.1.one, b.ax.norm_one 0 u]

theorem principalOnBaseIsSeen : PrincipalOnBaseIsSeen k p κ red s t φ := by
  intro hB K _ _ _ F _ _ _ _ b I hBI cB a u ha hprin hPS
  have : FaithfulSMul k (b.T.Kf 0) := (faithfulSMul_iff_algebraMap_injective k _).2 (by
    rw [IsScalarTower.algebraMap_eq k K (b.T.Kf 0)]
    exact (algebraMap K (b.T.Kf 0)).injective.comp (FaithfulSMul.algebraMap_injective k K))
  obtain ⟨R, hRg, hc, -⟩ := hPS
  obtain ⟨R0, hR0, -, -, -, A, -, hRA, hdom⟩ := hRg.1
  have hloc : IsLocalSubalgebra R := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hRA).1
  have hR0' := hR0
  rw [b.T.base_X] at hR0'
  obtain ⟨R₁, hR₁, rfl⟩ := hR0'
  obtain ⟨g, hg⟩ := hprin R₁ hR₁
  have hup : pullToExtension (K' := b.T.Kf 0) F.X a (mapToExtensionField R₁) = spanIn (mapToExtensionField R₁) {algebraMap K (b.T.Kf 0) g} := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.pullToExtension_mapToExtensionField, hg, ← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.spanIn_mapToExtensionField_image, Set.image_singleton]
  have hR₁loc : IsLocalSubalgebra R₁ := by
    obtain ⟨A₁, -, hA₁, -⟩ := exists_isNormalAffineChart_of_mem b.B.F.var hR₁
    exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hA₁).1
  have hOv : ∀ R' ∈ b.B.F.X, ∃ Rx ∈ F.X, Dominates R' Rx := by
    intro R' hR'
    obtain ⟨Rx, hRx, -, -, -, -, -, -, hd⟩ := hBI.2.1.1 hR'
    exact ⟨Rx, hRx, hd⟩
  obtain ⟨Rx, hRx, hd1⟩ := hOv R₁ hR₁
  have hpa : pullback F.X a R₁ = spanIn R₁ (a Rx) := (idealSheafProperties_of_frobeniusLiftBase hB).pull_at F.var hRx hR₁loc hd1
  have hgR : g ∈ R₁ := by
    have : g ∈ pullback F.X a R₁ := hg ▸ subset_spanIn (Set.mem_singleton g)
    rw [hpa] at this
    exact spanIn_subset_of_subset (fun x hx => hd1.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal F.var ha.1 hRx hx)) this
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf, hf0⟩ := exists_mem_ne_zero_of_isCoherentIdeal F.var ha.1 hRx
    have : f ∈ pullback F.X a R₁ := by rw [hpa]; exact subset_spanIn hf
    rw [hg] at this
    exact hf0 (SpanIn.eq_zero_of_mem_spanIn_zero R₁ this)
  have hcos : pullback F.X F.π R₁ ⊆ radicalIn R₁ {g} := by
    have h := ((idealSheafProperties_of_frobeniusLiftBase hB).pull_idl F.var (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isOpenSubspace_self b.B.F.var) hOv ha.1).2.1 _ ha.2.2 R₁ hR₁
    rw [hg, SpanIn.radicalIn_spanIn] at h
    have e2 : pullback F.X (pullback F.X F.π) R₁ = pullback F.X F.π R₁ := by
      rw [(idealSheafProperties_of_frobeniusLiftBase hB).pull_at F.var hRx hR₁loc hd1, (idealSheafProperties_of_frobeniusLiftBase hB).pull_at F.var hRx hR₁loc hd1,
        (idealSheafProperties_of_frobeniusLiftBase hB).pull_self F.var F.idl hRx]
    rwa [e2] at h
  have hmono : algebraMap K (b.T.Kf 0) g ∈ boundaryMonoid (pullback (b.T.X' 0).F.X (b.T.X' 0).F.π) R := by
    refine ⟨hdom.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.algebraMap_mem_mapToExtensionField_iff.2 hgR), (map_ne_zero _).2 hg0, ?_⟩
    rw [(idealSheafProperties_of_frobeniusLiftBase hB).pull_at (b.T.X' 0).F.var hR0 hloc hdom, ZeroRadiusTube.boundaryIdeal_zero_mapToExtensionField (idealSheafProperties_of_frobeniusLiftBase hB) b hR₁, hBI.2.2 R₁ hR₁]
    apply Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.spanIn_subset_radicalIn
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨hfR, n, hn⟩ := hcos hf
    refine ⟨hdom.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.algebraMap_mem_mapToExtensionField_iff.2 hfR), n, ?_⟩
    have h' : algebraMap K (b.T.Kf 0) (f ^ n) ∈ spanIn (mapToExtensionField (K' := b.T.Kf 0) R₁) {algebraMap K (b.T.Kf 0) g} := by
      rw [← Set.image_singleton, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.spanIn_mapToExtensionField_image]; exact ⟨_, hn, rfl⟩
    rw [map_pow] at h'
    exact spanIn_subset_spanIn_of_le hdom.1 h'
  refine ⟨R, hRg, hc, {algebraMap K (b.T.Kf 0) g}, ?_, ?_, ?_⟩
  · rw [Finset.coe_singleton, Set.singleton_subset_iff]
    exact hmono
  · rw [Finset.coe_singleton, (idealSheafProperties_of_frobeniusLiftBase hB).pull_at (b.T.X' 0).F.var hR0 hloc hdom, hup]
    exact spanIn_subset_spanIn_of_subset (spanIn_subset_spanIn_of_le hdom.1)
  · intro m hm
    rw [Finset.mem_singleton] at hm
    subst hm
    exact ((valuativePointProperties_of_frobeniusLiftBase hB).norm (b.T.X' 0).F.var hR0 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates hc hdom) (Set.finite_singleton _)
      (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.algebraMap_mem_mapToExtensionField_iff.2 hgR)) hup).2 _
      (hup ▸ subset_spanIn (Set.mem_singleton _))

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
