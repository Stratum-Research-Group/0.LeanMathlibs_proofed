import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.IdealSheafOnBaseField
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Classical
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u

namespace IdealSheafOnBaseField
section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {m : ℕ} {t : Fin m → k} {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isSeenMonomiallyAt_pullToExtension (hNb : NormalizedBlowupProperties k) (hId : IdealSheafProperties k) (hPt : ValuativePointProperties k) (F : EquivariantBoundaryVariety k K 0) (b : BaseGermData k p κ t K) (I : IdealSheaf k K) (hBI : IsBaseIn F b I) (rB : CubeStableModel b.V t b.B b.T 0)
    (r : StableModel F) (d : ℕ) (hpull : ∀ R ∈ b.B.F.X, pullback F.X r.1 R = idealMul (idealPow (pullback F.X I) d) (idealSheafOnBaseField b rB.1) R)
    (u : CubeNormSphere b.T 0) (cB : IdealSheaf k (b.T.Kf 0)) (hPS : IsSeenMonomiallyAt (b.T.X' 0).F cB rB.1 u.1) :
    IsSeenMonomiallyAt (b.T.X' 0).F cB (pullToExtension (K' := b.T.Kf 0) F.X r.1) u.1 := by
  have : FaithfulSMul k (b.T.Kf 0) := faithfulSMul_field b
  obtain ⟨R, hRg, hc, T, hTm, hJT, hTv⟩ := hPS
  obtain ⟨R0, hR0, -, -, -, A, -, hRA, hdom⟩ := hRg.1
  have hloc : IsLocalSubalgebra R := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hRA).1
  have hR0' := hR0
  rw [b.T.base_X] at hR0'
  obtain ⟨R₁, hR₁, rfl⟩ := hR0'
  have hBW : b.B.F.X ⊆ normalizedBlowup F.X I := hBI.2.1.1
  obtain ⟨g, hg⟩ := (hNb.var F.var hBI.1.1).2.2.1 R₁ (hBW hR₁)
  have hOv : ∀ R' ∈ b.B.F.X, ∃ Rx ∈ F.X, Dominates R' Rx := by
    intro R' hR'
    obtain ⟨Rx, hRx, -, -, -, -, -, -, hd⟩ := hBW hR'
    exact ⟨Rx, hRx, hd⟩
  have hIB : IsCoherentIdeal b.B.F.X (pullback F.X I) :=
    (hId.pull_idl F.var (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isOpenSubspace_self b.B.F.var) hOv hBI.1.1).1
  have hR₁loc : IsLocalSubalgebra R₁ := by
    obtain ⟨A₁, -, hA₁, -⟩ := exists_isNormalAffineChart_of_mem b.B.F.var hR₁
    exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hA₁).1
  obtain ⟨Rx, hRx, hd1⟩ := hOv R₁ hR₁
  have hpa : pullback F.X I R₁ = spanIn R₁ (I Rx) := hId.pull_at F.var hRx hR₁loc hd1
  have hgR : g ∈ R₁ := by
    have : g ∈ pullback F.X I R₁ := hg ▸ subset_spanIn (Set.mem_singleton g)
    rw [hpa] at this
    exact spanIn_subset_of_subset (fun x hx => hd1.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal F.var hBI.1.1 hRx hx)) this
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf, hf0⟩ := exists_mem_ne_zero_of_isCoherentIdeal F.var hBI.1.1 hRx
    have : f ∈ pullback F.X I R₁ := by rw [hpa]; exact subset_spanIn hf
    rw [hg] at this
    exact hf0 (SpanIn.eq_zero_of_mem_spanIn_zero R₁ this)
  have hcos : pullback F.X F.π R₁ ⊆ radicalIn R₁ {g} := by
    have h := (hId.pull_idl F.var (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isOpenSubspace_self b.B.F.var) hOv hBI.1.1).2.1 _ hBI.1.2.2 R₁ hR₁
    rw [hg, SpanIn.radicalIn_spanIn] at h
    have e2 : pullback F.X (pullback F.X F.π) R₁ = pullback F.X F.π R₁ := by
      rw [hId.pull_at F.var hRx hR₁loc hd1, hId.pull_at F.var hRx hR₁loc hd1,
        hId.pull_self F.var F.idl hRx]
    rwa [e2] at h
  have hmono : algebraMap K (b.T.Kf 0) g ∈ boundaryMonoid (pullback (b.T.X' 0).F.X (b.T.X' 0).F.π) R := by
    refine ⟨hdom.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.algebraMap_mem_mapToExtensionField_iff.2 hgR), (map_ne_zero _).2 hg0, ?_⟩
    rw [hId.pull_at (b.T.X' 0).F.var hR0 hloc hdom, ZeroRadiusTube.boundaryIdeal_zero_mapToExtensionField hId b hR₁, hBI.2.2 R₁ hR₁]
    apply Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.spanIn_subset_radicalIn
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨hfR, n, hn⟩ := hcos hf
    refine ⟨hdom.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.algebraMap_mem_mapToExtensionField_iff.2 hfR), n, ?_⟩
    have h' : algebraMap K (b.T.Kf 0) (f ^ n) ∈ spanIn (mapToExtensionField (K' := b.T.Kf 0) R₁) {algebraMap K (b.T.Kf 0) g} := by
      rw [← Set.image_singleton, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.spanIn_mapToExtensionField_image]; exact ⟨_, hn, rfl⟩
    rw [map_pow] at h'
    exact spanIn_subset_spanIn_of_le hdom.1 h'
  have hup : pullToExtension (K' := b.T.Kf 0) F.X I (mapToExtensionField R₁) = spanIn (mapToExtensionField R₁) {algebraMap K (b.T.Kf 0) g} := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.pullToExtension_mapToExtensionField, hg, ← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.spanIn_mapToExtensionField_image, Set.image_singleton]
  have hcu1 : u.1.IsCentredAt (mapToExtensionField R₁) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates hc hdom
  have hcw1 : (restrictToSubfield (K := K) u.1).IsCentredAt R₁ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.restrictToSubfield_isCentredAt_iff.2 hcu1
  have hgv : u.1.v (algebraMap K (b.T.Kf 0) g) ≤ idealNorm (b.T.X' 0).F.X (pullToExtension (K' := b.T.Kf 0) F.X I) u.1 :=
    (hPt.norm (b.T.X' 0).F.var hR0 hcu1 (Set.finite_singleton _)
      (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.algebraMap_mem_mapToExtensionField_iff.2 hgR)) hup).2 _
      (hup ▸ subset_spanIn (Set.mem_singleton _))
  have hnorm : idealNorm (b.T.X' 0).F.X (pullToExtension (K' := b.T.Kf 0) F.X r.1) u.1 =
      idealNorm (b.T.X' 0).F.X (pullToExtension (K' := b.T.Kf 0) F.X I) u.1 ^ d * idealNorm (b.T.X' 0).F.X rB.1 u.1 := by
    rw [b.T.base_X, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.idealNorm_pullToExtension, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.idealNorm_pullToExtension, ← mapIdealSheaf_idealSheafOnBaseField b rB.1, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.idealNorm_mapIdealSheaf,
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.NormSphereCongruence.idealNorm_congr b.B.F.X hpull]
    have hIpow : IsCoherentIdeal b.B.F.X (idealPow (pullback F.X I) d) := (hId.ops hIB hIB).2.2.1 d
    rw [(hPt.norm_ops b.B.F.var hIpow (isCoherentIdeal_idealSheafOnBaseField b rB) ⟨R₁, hR₁, hcw1⟩).1,
      (hPt.norm_ops b.B.F.var hIB hIB ⟨R₁, hR₁, hcw1⟩).2.2.1 d]
  refine ⟨R, hRg, hc, T.image (fun t => algebraMap K (b.T.Kf 0) g ^ d * t), ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨t, ht, rfl⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators.mul_mem_boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators.pow_mem_boundaryMonoid hmono d) (hTm ht)
  · obtain ⟨-, -, S, hSf, -, hS⟩ := hId.at_pt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isOpenSubspace_self b.B.F.var) (isCoherentIdeal_idealSheafOnBaseField b rB) hR₁
    have hSsub : S ⊆ idealSheafOnBaseField b rB.1 R₁ := hS ▸ subset_spanIn
    have hMG := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators.idealMul_idealPow_eq_spanIn_pow_mul (P := pullback F.X I) (m := idealSheafOnBaseField b rB.1) hg (T := hSf.toFinset)
      (by rw [Set.Finite.coe_toFinset]; exact hS) (by rw [Set.Finite.coe_toFinset]; exact hSsub) d).1
    rw [Finset.coe_image, Set.Finite.coe_toFinset] at hMG
    rw [hId.pull_at (b.T.X' 0).F.var hR0 hloc hdom, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.pullToExtension_mapToExtensionField]
    apply spanIn_subset_spanIn_of_subset
    rintro _ ⟨x, hx, rfl⟩
    rw [hpull R₁ hR₁] at hx
    have hx2 : algebraMap K (b.T.Kf 0) x ∈
        spanIn (mapToExtensionField (K' := b.T.Kf 0) R₁) (algebraMap K (b.T.Kf 0) '' ((fun t => g ^ d * t) '' S)) := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.spanIn_mapToExtensionField_image]; exact ⟨x, hMG hx, rfl⟩
    refine spanIn_subset_spanIn_of_subset ?_ (spanIn_subset_spanIn_of_le hdom.1 hx2)
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rw [map_mul, map_pow]
    have hs1 : algebraMap K (b.T.Kf 0) s ∈ rB.1 (mapToExtensionField R₁) := by
      rw [← image_algebraMap_idealSheafOnBaseField b rB.1]; exact ⟨s, hSsub hs, rfl⟩
    have hs2 : algebraMap K (b.T.Kf 0) s ∈ pullback (b.T.X' 0).F.X rB.1 R :=
      subset_spanIn ⟨mapToExtensionField R₁, hR0, hdom, hs1⟩
    exact mul_mem_spanIn_image_mul _ (hJT hs2)
  · intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨t, ht, rfl⟩ := hm
    have hgu : algebraMap K (b.T.Kf 0) g ∈ u.1.R := hc.1 (hdom.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.algebraMap_mem_mapToExtensionField_iff.2 hgR))
    have htu : t ∈ u.1.R := hc.1 (hTm ht).1
    rw [hnorm, u.1.mul _ (pow_mem hgu d) _ htu, localSeminorm_toFun_pow u.1 hgu d]
    exact mul_le_mul (pow_le_pow_left₀ (u.1.nonneg _) hgv d) (hTv t ht) (u.1.nonneg _)
      (pow_nonneg ((u.1.nonneg _).trans hgv) d)

end

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}

theorem stableModelOfBaseLiftsToVariety_of_normalizationFinite (hNF : NormalizationFinite k) : StableModelOfBaseLiftsToVariety k p κ red s t φ := by
  intro hB K _ _ _ F h hP hM hF b I hBI rB
  obtain ⟨r, d, hpull, hnbl, hJ', hJ'idl⟩ := exists_stableModel_pullback_eq_idealMul_idealSheafOnBase (modelProperties_of_frobeniusLiftBase hNF hB) (idealSheafProperties_of_frobeniusLiftBase hB) (extensionByClosure_of_frobeniusLiftBase hB)
    (blowupBlowupEqBlowupMul_of_frobeniusLiftBase hNF hB) F.toEquivariantBoundaryVariety b I hBI rB
  exact ⟨r, fun u => ⟨blowupsAgreeAtCenter_of_normalizedBlowup_eq hNF hB F h hP hM hF b I hBI rB r hnbl hJ' hJ'idl u,
    fun cB hPS => isSeenMonomiallyAt_pullToExtension (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB) (idealSheafProperties_of_frobeniusLiftBase hB) (valuativePointProperties_of_frobeniusLiftBase hB) F.toEquivariantBoundaryVariety b I hBI rB r d hpull u cB hPS⟩⟩
end
end IdealSheafOnBaseField

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}
theorem stableModelOfBaseLiftsToVariety_of_normalizationFinite (hNF : NormalizationFinite k) : StableModelOfBaseLiftsToVariety k p κ red s t φ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.IdealSheafOnBaseField.stableModelOfBaseLiftsToVariety_of_normalizationFinite hNF
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
