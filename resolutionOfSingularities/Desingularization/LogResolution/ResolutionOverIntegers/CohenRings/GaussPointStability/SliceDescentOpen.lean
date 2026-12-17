import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeNormSphere
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SliceCubeGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenMonomialBoundOnSlice
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ}
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem mem_levelUnitLocus_of_hasLevelDataAt (h : BaseGermAxioms V t B T) {i : ℕ} (a b : StableRationalIdeal V t B T i) (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1))
    (W0 : PointSpace k (T.Kf (i+1))) (R : Subalgebra k (T.Kf (i+1))) (hR : R ∈ W0) (hc : u.1.IsCentredAt R)
    (hlev : HasLevelDataAt a b w u R) (hμ : u.1.v (T.μ i) = Real.exp (logNorm a w - logNorm b w)) : R ∈ levelUnitLocus T i a b W0 := by
  obtain ⟨hμR, a', b', g, ha', hb', hA, hB, hsp, hva, hvb⟩ := hlev
  refine ⟨hR, a', b', hA, hB, ?_⟩
  have hna := (h.norm_pos i a.J a.hJ w).1
  have hnb := (h.norm_pos i b.J b.hJ w).1
  have hμu : T.μ i ∈ u.1.R := hc.1 hμR
  have hr : u.1.v (T.μ i ^ (a.D * b.D) * b') = u.1.v a' := by
    rw [u.1.mul _ (u.1.R.pow_mem hμu _) _ (hc.1 hb'), Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.localSeminorm_pow u.1 _ hμu, hμ, hvb, hva]
    exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.exp_log_div_sub_pow_mul_pow_eq _ _ a.D b.D hna hnb a.hD b.hD
  exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isUnit_div_of_spanIn_pair_eq_singleton u.1 R hc a' _ g ha' (R.mul_mem (R.pow_mem hμR _) hb') hsp hr.symm
    (by rw [hva]; exact pow_pos hna _)

theorem sliceDescentOpen_of_sliceCubeGeometry [FaithfulSMul k K] (h : BaseGermAxioms V t B T) (hCL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices.ExistsCubeLiftWithNorm k)
    (hcube : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame (T.X' i).F 1 (T.μ i) (T.X' (i+1)).F) (H : SliceCubeGeometry V t B T)
    (H2 : DescentIsOpenInBlowup V t B T) (H1 : ExistsMonomialGeneratorOfPrincipalOnCube V t B T) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GermSlice.SliceDescentOpen V t B T := by
  intro i a b J Ξ s₁ s₂
  obtain ⟨W0, A, hW0, hS, hEQ, hD3'⟩ := H i a b J Ξ s₁ s₂
  obtain ⟨I, hI, hUo, hUi, hUe⟩ := H2 i a b W0 hW0
  have hD1 := H1 i a b J W0 hW0
  have hD3 := fun s hs => hD3' s hs I hI hUo
  refine ⟨I, descent T i a b W0, hI, hUo, hUi, hUe, fun w h1 h2 h3 => ?_⟩
  obtain ⟨u, hres, hwall, hμ⟩ := exists_cubeNormSphere_log_idealNorm_eq hCL i (hcube i) w (logNorm a w - logNorm b w) h1.le h2.le
  have hon : LiesOnWall a b w u := ⟨hres, h1, h2, hwall⟩
  obtain ⟨pa, pb, pJ⟩ := h3 u hres hwall
  obtain ⟨R, hRW, hc, hlev, hJp⟩ := hS w u hon pa pb pJ
  obtain ⟨R₀, hR₀, hc₀, g, hg, hgJ⟩ := hD1 u R (mem_levelUnitLocus_of_hasLevelDataAt h a b w u W0 R hRW hc hlev hμ) hc hJp
  rw [hres] at hc₀
  have hJR := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.idealSheaf_subset_of_isCoherentIdeal _ J.J (T.X' i).F.var J.hJ.1
  refine ⟨⟨R₀, hR₀, hc₀, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isMonomiallyBoundedAt_of_pullback_eq_spanIn_singleton (T.X' i).F J.J hJR w.1 R₀ hc₀ g hg hgJ⟩, fun s hs ha hb he => ?_⟩
  obtain ⟨he1, he2⟩ := he u hres hwall
  obtain ⟨R', hR', hc', hlev'⟩ := hEQ s hs w u hon pa pb pJ ha hb he1 he2
  exact hD3 s hs w u R' hres ⟨mem_levelUnitLocus_of_hasLevelDataAt h a b w u W0 R' hR'.1 hc' hlev' hμ, hR'.2⟩ hc' ha hb
end

theorem sliceDescentOpenForAllFaithfulBases_of_sliceCubeGeometry (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k) (hCL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices.ExistsCubeLiftWithNorm k)
    (hT : TowerStepIsCubeFrame k p κ red s t φ) (H : SliceCubeGeometryForAllBases k p κ red s t φ) : SliceDescentOpenForAllFaithfulBases k p κ red s t φ := by
  intro hW K _ _ _ O _ _ _ V B T h hV hB
  obtain ⟨H1, H2, H3⟩ := H hW K O V B T h hV hB
  exact sliceDescentOpen_of_sliceCubeGeometry h hCL (hT hW K B T) H1 H2 H3

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus
