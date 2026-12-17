import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.EquivariantLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SideLevelIdeal.CubeStableModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

theorem exists_cubeStableModel_succ_of_cubeProperties [FaithfulSMul k K] [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e : ℕ}
    {s : Fin e → k} {φ : k →+* k} {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}
    (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry.GeometricInputs k t) (hTP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase k t) (hMI : MonomialIdealInvariant k) (hk : FrobeniusLiftBase k p κ red s t φ)
    (hV : IsGoodPerfectValuation k p κ t V B) (hB : IsAdmissibleBase k p t B) (hG : BaseGermAxioms V t B T) {i : ℕ} (a b : StableRationalIdeal V t B T i) (sU : CubeStableModel V t B T i)
    (Ut : PointSpace k (T.Kf i)) (hC : CubeProperties V t B T i a b sU Ut) :
    ∃ (Is : CubeStableModel V t B T (i+1)) (mm0 : IdealSheaf k (T.Kf (i+1))),
      InvariantMonomialIdeal.IsRegularInvariantOpenOfModel (T.X' (i+1)).F Is.1 (normalizedBlowup (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) mm0) ∧
      InvariantMonomialIdeal.IsInvariantMonomialIdeal (T.X' (i+1)).F (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) mm0 ∧
      (∀ R' ∈ normalizedBlowup (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) mm0,
        IsPrincipalAt (Slices.levelIdeal (T.X' i).F (rationalPowerRatio a b) (T.μ i)) R' ∧ IsStrictNormalCrossingsPrincipal (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R') ∧
      (∀ (u : CubeNormSphere T (i+1)) (R' : Subalgebra k (T.Kf (i+1))), R' ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i) →
        u.1.IsCentredAt R' → ∃ R'' ∈ normalizedBlowup (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) mm0, u.1.IsCentredAt R'') ∧
      (∀ (u : CubeNormSphere T (i+1)) (R' : Subalgebra k (T.Kf (i+1))), R' ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i) →
        u.1.IsCentredAt R' → ∀ J, (T.X' (i+1)).F.IsAdmissibleIdeal (T.X' (i+1)).F.X J →
        InvariantMonomialIdeal.IsMonomiallyBoundedOn (T.X' (i+1)).F (normalizedBlowup (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) mm0) J u.1 →
        Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F (pullToExtension (T.X' i).F.X sU.1) J u.1) ∧
      (∀ R'' ∈ normalizedBlowup (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) mm0,
        IsLocalSubalgebra R'' ∧ ∃ R' ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i), Dominates R'' R') ∧
      (∀ (u : CubeNormSphere T (i+1)) (R'' : Subalgebra k (T.Kf (i+1))),
        R'' ∈ normalizedBlowup (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) mm0 → u.1.IsCentredAt R'' →
        ∀ J, (T.X' (i+1)).F.IsAdmissibleIdeal (T.X' (i+1)).F.X J → IsPrincipalAt (pullback (T.X' (i+1)).F.X J) R'' →
        InvariantMonomialIdeal.IsMonomiallyBoundedOn (T.X' (i+1)).F (normalizedBlowup (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) mm0) J u.1) := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T i
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T (i+1)
  have hsnc : ∀ R ∈ B.F.X, IsPrincipalAt B.F.π R := fun R hR => (B.snc R hR).2
  have hW1v := (H.model.var hC.model).1
  have hCuv := H.var.openVar (T.Kf (i+1)) _ _ hW1v hC.op hC.ne
  have hCuCu : IsOpenSubspace (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i))
      (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) := ⟨subset_rfl, hC.op.2⟩
  have hOvCu : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) (T.X' (i+1)).F.X :=
    fun R h => exists_dominates_mem_space_of_isBlowupModel H.model hC.model (hC.op.1 h)
  have hGS : IsGoodOverBase (T.X' (i+1)).F.X (T.X' (i+1)).F.π (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) :=
    ⟨(T.X' (i+1)).F.var, (T.X' (i+1)).F.idl, hCuv, hOvCu, fun R h => (hC.good R h).1⟩
  obtain ⟨V', ⟨m0, hm0I, hm0mono, rfl⟩, hV'snc, -⟩ := hTP (T.Kf (i+1)) (T.X' (i+1)).F.X (T.X' (i+1)).F.π
    (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) [Slices.levelIdeal (T.X' i).F (rationalPowerRatio a b) (T.μ i)]
    (T.X' (i+1)).F.p (T.X' (i+1)).F.p_prime (T.X' (i+1)).F.p_nonunit (T.X' (i+1)).F.pπ
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base hB.2.1 (T.X' (i+1))) hGS
    (fun R h => Or.inl (hC.good R h).2.1) (by
      intro J hJ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
      subst hJ; exact hC.lev)
  have hm0inv := hMI (T.Kf (i+1)) (i+1) (T.X' (i+1)).F _ _ m0 hC.model hC.op hC.inv (fun R h => (hC.good R h).1)
    hm0I hm0mono
  have hm0Q : (T.X' (i+1)).F.IsAdmissibleIdeal (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) m0 :=
    ⟨hm0I, hm0inv, BoundaryIdealPrincipal.isCosupportedIn_of_isMonomialIdealAt H.idls hCuCu hm0I hm0mono⟩
  obtain ⟨I2, hI2Q, hVsO⟩ := RegularLogBlowup.blowupOfInvariantOpenIsOpenInModel_of_modelProperties k H.model H.normalizedBlowupProperties (T.Kf (i+1)) (i+1) (T.X' (i+1)).F _ _ m0 hC.upQ hC.op
    hC.ne hC.inv hm0Q
  have hW2 : (T.X' (i+1)).F.IsBlowupModel (normalizedBlowup (T.X' (i+1)).F.X I2) := ⟨I2, hI2Q, rfl⟩
  have hW2v := (H.model.var hW2).1
  have hVsinv := RegularLogBlowup.isCoveredByHomogeneousCharts_normalizedBlowup k H.nbl2.isVariety_normalizedBlowup H.var.openVar hC.upQ hC.op hC.inv hm0Q
  have hsnc2 : ∀ R ∈ normalizedBlowup (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) m0,
      IsStrictNormalCrossingsPrincipal (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R :=
    fun R h => ⟨(hV'snc R h).1, (pullback_boundaryIdeal_principal_monomial_of_isModel H.base H.var H.idls H.model hsnc (T.X' (i+1)) hW2 (hVsO.1 h)).1⟩
  have hloc2 : ∀ R ∈ normalizedBlowup (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) m0, IsLocalSubalgebra R :=
    fun R h => isLocalRing_of_mem_isNormalVariety H.base hW2v (hVsO.1 h)
  have hVsne : (normalizedBlowup (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) m0).Nonempty := by
    have htop := H.var.top hCuv
    obtain ⟨-, hsp, T0, -, ⟨f, hfT, hf0⟩, hT0⟩ := H.idls.at_pt hCuCu hm0I htop
    have hf : f ∈ m0 ⊤ := by rw [hT0]; exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.mem_spanIn_of_mem hfT
    have h1 : (1 : T.Kf (i+1)) ∈ m0 ⊤ := by
      rw [← hsp]
      have : (1 : T.Kf (i+1)) = (⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k (T.Kf (i+1)))) • f := by
        show 1 = f⁻¹ * f; rw [inv_mul_cancel₀ hf0]
      rw [this]; exact Submodule.smul_mem _ _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.mem_spanIn_of_mem hf)
    exact ⟨⊤, (H.nbl2.isVariety_normalizedBlowup (T.Kf (i+1)) (i+1) (T.X' (i+1)).F _ m0 hCuv hC.inv hm0I hm0inv).2.2.2.1 ⊤ htop h1⟩
  have hVseq := H.logBlowup_equivariant K (T.Kf (i+1)) p O V κ red e m s t φ hk hV.1 hV.2.2.1 ⟨B.F, hB.1, hB.2.1, fun R hR => (B.snc R hR).2⟩ B.N (i+1)
    (T.X' (i+1)) ⟨B.N_pos, B.snc⟩ (hV.2.2.2.2 (i+1) (T.Kf (i+1)) (T.X' (i+1))) _ _ m0 hC.model hC.op hC.inv hC.eqv hm0I hm0inv
    hm0mono (fun R h => good_of_snc (hsnc2 R h))
  obtain ⟨Is, hIs, hVsO'⟩ := H.ext K (T.Kf (i+1)) p O V κ red e m s t φ hk hV.1 hV.2.2.1 hV.2.2.2.1.2
    ⟨B.F, hB.1, hB.2.1, fun R hR => (B.snc R hR).2⟩ B.N (i+1) (T.X' (i+1)) ⟨B.N_pos, B.snc⟩ (hV.2.2.2.2 (i+1) (T.Kf (i+1)) (T.X' (i+1))) I2 _ hI2Q hVsO hVsne hVsinv hVseq
  refine ⟨⟨Is, hIs.2⟩, m0, ⟨hIs.1, hVsO', hVsne, hVsinv, hsnc2⟩, ⟨hm0I, hm0inv, hm0mono⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro R h
    refine ⟨?_, hsnc2 R h⟩
    obtain ⟨R', hR', hd⟩ := PrincipalAtCenter.exists_dominates_of_mem_normalizedBlowup h
    have hp := (hV'snc R h).2 _ (List.mem_singleton_self _)
    have hev : ∀ S ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i), ∀ S', IsLocalSubalgebra S' → Dominates S' S →
        Slices.levelIdeal (T.X' i).F (rationalPowerRatio a b) (T.μ i) S' = pullback (T.X' (i+1)).F.X (levelIdeal a b) S' := by
      intro S hS S' hS' hd'
      obtain ⟨hlS, R₀, hR₀, hSd, hl₀, -, -, -, R₁, hR₁, hd₁, -⟩ := hC.above S hS S' hS' hd'
      exact levelIdeal_eq_pullback_of_dominates H.var H.idls a b hR₀ hS' hSd hlS hl₀ hR₁ hd₁
    have hloc1 : ∀ S ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i), IsLocalSubalgebra S :=
      fun S hS => isLocalRing_of_mem_isNormalVariety H.base hW1v (hC.op.1 hS)
    obtain ⟨g, hg⟩ := hp
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.pullback_congr (fun S hS => hev S hS S (hloc1 S hS) ⟨le_rfl, subset_rfl⟩),
      H.idls.pull_pull (T.X' (i+1)).F.var hCuv hOvCu (hloc2 R h) ⟨R', hR', hd⟩] at hg
    exact ⟨g, by rw [hev R' hR' R (hloc2 R h) hd]; exact hg⟩
  · intro u R' hR' c
    exact exists_isCenteredAt_mem_blowup_of_mem_tube H.base H.var H.normalizedBlowupProperties H.valuation_point H.model hC.model hC.op hm0I hm0Q.2.2 (mem_tube_of_mem_normSphere_of_isCenteredAt u.2 hR' c)
  · intro u R' hR' c J hJ hps
    have h1 := H.isMonomiallyBoundedOn_of_normalizedBlowup (T.Kf (i+1)) (i+1) (T.X' (i+1)).F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base hB.2.1 (T.X' (i+1))) _ _ m0 J u.1 hC.model hC.op hC.inv
      (fun R h => ⟨(hC.good R h).1, (hC.good R h).2.1⟩) hm0I hm0inv hm0mono hJ u.2 (mem_tube_of_mem_normSphere_of_isCenteredAt u.2 hR' c) hps
    exact (monomialCondition_iff_on_blowup _ _ _ _).2 (monomialConditionOn_mono hC.op.1 h1)
  · intro R h
    obtain ⟨R', hR', hd⟩ := PrincipalAtCenter.exists_dominates_of_mem_normalizedBlowup h
    exact ⟨hloc2 R h, R', hR', hd⟩
  · intro u R h c J hJ hpr
    obtain ⟨g, hg⟩ := hpr
    obtain ⟨R₀, hR₀, hd⟩ := exists_dominates_mem_space_of_isBlowupModel H.model hW2 (hVsO.1 h)
    have hgM := PrincipalAtCenter.mem_boundaryMonoid_of_pullback_eq_spanIn_singleton _ H.idls hJ hR₀ (hloc2 R h) hd hg
    refine ⟨R, h, good_of_snc (hsnc2 R h), c, {g}, ?_, ?_, ?_⟩
    · rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hgM
    · rw [Finset.coe_singleton, hg]
    · intro m hm
      rw [Finset.mem_singleton] at hm
      subst hm
      exact (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.mem_and_le_idealNorm_of_mem_pullback (T.X' (i+1)).F.X J (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.idealSheaf_subset_of_isCoherentIdeal _ J (T.X' (i+1)).F.var hJ.1) u.1 R c m
        (by rw [hg]; exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.mem_spanIn_of_mem rfl)).2
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SideLevelIdeal.CubeStableModel
