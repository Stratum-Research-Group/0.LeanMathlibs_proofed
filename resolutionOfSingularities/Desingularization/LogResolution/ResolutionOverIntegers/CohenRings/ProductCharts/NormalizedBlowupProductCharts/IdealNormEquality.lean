import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.BoundaryMonoidSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.LocalSeminormOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ProductChartUniformBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace IdealNormComparison

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
variable {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem sees_of_idealNorm_eq (hN : ProductPullbackNormAndSncPrincipal.NormalizedBlowupCommutesWithProjection kb) (hC : ProductPullbackNormAndSncPrincipal.PartOfRegularSystemOfParametersAscends kb) (hPr : ProductChartUniformBallOfGeneratorMem kb) (hUniformBallGaussNormBound : UniformBallGaussNormBound kb)
    (hTP : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint kb) (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (Ib Jb : IdealSheaf kb yy.tiltData.Kb) (hI : IsCoherentIdeal yy.tiltData.T.Fb.X Ib)
    (hIc : IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π)) (hJ : IsCoherentIdeal yy.tiltData.T.Fb.X Jb)
    (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : TiltPoint Vp kb yy.tiltData.Kb) (hζ : ζ ∈ yy.A.F.tube yy.A.space) (hzw : LiesOverSeminormPoint z.1 ζ)
    (hτ : TiltPointRestriction.IsRestriction yy.ib z.1 τ) {Rb : Subalgebra kb yy.tiltData.Kb} (hRb : IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb)
    (hsnc : IsSncAt (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) Rb)
    (hconst : ∀ (τ' : TiltPoint Vp kb yy.tiltData.Kb) (w wb : LocalSeminorm kb yy.tiltData.Kb), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.InTiltUnitBall (V := Vp) (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π)
          (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ τ' → τ.LiesOver w → τ'.LiesOver wb →
          idealNorm yy.tiltData.T.Fb.X Jb wb = idealNorm yy.tiltData.T.Fb.X Jb w) :
    yy.A.IsDominatedAt (prodPullbackIdeal yy Ib) (prodPullbackIdeal yy Jb) ζ := by
  obtain ⟨_, _, _, hBW⟩ := id hstd.1
  have hWv : IsNormalVariety (normalizedBlowup yy.tiltData.T.Fb.X Ib) :=
    ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.normalizedBlowupProperties kb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.isFrobeniusFinite_of_frobeniusLiftBase hBW)).var yy.tiltData.T.Fb.var hI).1
  obtain ⟨hN1, hN2⟩ := hN p O Vp Λ red t KV F eqv V Tv r₀ om hstd yy Ib hI hIc ζ z τ hζ hzw hτ
  obtain ⟨R', hR', rfl⟩ := hN2 Rb hRb
  obtain ⟨hRbn, Ab, h, hAb, hgA, hh, h0, hR'A⟩ := hN1 R' hR'
  obtain ⟨h1, h2, T, h3, h4, -⟩ := ProductPullbackNormAndSncPrincipal.pullback_eq_spanIn_monomial_at_normalizedBlowup yy Ib Jb hJ hR'.1 hRbn
  obtain ⟨-, w0, hw0, hw0c⟩ := hRb
  have hdom := exists_dominates_of_mem_normalizedBlowup hRbn
  have hbd0 := idealNorm_nonneg_and_le_of_mem_pullback yy.tiltData.T.Fb.var hJ w0 hw0c hdom
  have hc0 : 0 ≤ idealNorm yy.tiltData.T.Fb.X Jb w0 := hbd0.1
  have hgR : yy.ib (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ∈ R' :=
    ((idealNorm_nonneg_and_le_of_mem_pullback yy.tiltData.T.Fb.var yy.tiltData.T.Fb.idl w0 hw0c hdom).2 _
      (by rw [h1]; exact Submodule.subset_span rfl)).1
  have hπb : pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π (R'.comap yy.ib) ⊆ (R'.comap yy.ib : Set yy.tiltData.Kb) :=
    fun f hf => ((idealNorm_nonneg_and_le_of_mem_pullback yy.tiltData.T.Fb.var yy.tiltData.T.Fb.idl w0 hw0c hdom).2 f hf).1
  have hA : ∀ φ, IsUnitBallPoint Vp (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) (R'.comap yy.ib) τ φ →
      ∀ g (hg : g ∈ pullback yy.tiltData.T.Fb.X Jb (R'.comap yy.ib)) (hgR : g ∈ R'.comap yy.ib),
      (fractionNorm Vp (φ ⟨g, hgR⟩) : ℝ) ≤ idealNorm yy.tiltData.T.Fb.X Jb w0 := by
    intro φ hφ g hg hgR
    obtain ⟨τ', hT', hle, rfl⟩ := TiltPointSeminorm.exists_inTiltUnitBall_of_isUnitBallPoint _ _ τ _ ⟨hRbn, w0, hw0, hw0c⟩ hπb φ hφ
    obtain ⟨-, ⟨-, w1, hw1, hw1c⟩, -⟩ := UnitBallPointExistence.exists_isUnitBallPoint_of_tubeUnit _ _ τ _ hWv ⟨hRbn, w0, hw0, hw0c⟩ τ' hT'
    have heq := hconst τ' w0 w1 hT' hw0 hw1
    have hb := ((idealNorm_nonneg_and_le_of_mem_pullback yy.tiltData.T.Fb.var hJ w1 hw1c hdom).2 g hg).2
    have hv : (fractionNorm Vp ((τ'.η.comp (Subalgebra.inclusion hle).toRingHom) ⟨g, hgR⟩) : ℝ) = w1.v g := by
      rw [hw1.2 g, seminorm_eq_fractionNorm_residueMap τ' (hle hgR)]; rfl
    rw [hv, ← heq]; exact hb
  have hTR : ∀ t ∈ T, t ∈ R'.comap yy.ib ∧ t ∈ pullback yy.tiltData.T.Fb.X Jb (R'.comap yy.ib) := by
    intro t ht
    have htJ : t ∈ pullback yy.tiltData.T.Fb.X Jb (R'.comap yy.ib) := by
      rw [h3]; exact Submodule.subset_span ht
    exact ⟨(hbd0.2 t htJ).1, htJ⟩
  have hTsub : yy.ib '' T ⊆ R' := by
    rintro _ ⟨t, ht, rfl⟩; exact (hTR t ht).1
  have hzc := le_support_and_seminorm_le_one_of_hasCenter hzw hR'.2
  have hPr' := hPr p O Vp yy.tiltData.Kb yy.A.K yy.ib yy.prod.β yy.prod.indep yy.prod.gen Ab h R'
    (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) yy.A.boundaryIdeal _ hAb hh h0 hR'A h1 hsnc h2 hgR z.1 τ hτ hzc.1 hzc.2
  have hB : ∀ ψ, IsUnitBallPoint Vp yy.A.boundaryIdeal R' z.1 ψ → ∀ f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.space (prodPullbackIdeal yy Jb) R',
      ∃ hf : f ∈ R', (fractionNorm Vp (ψ ⟨f, hf⟩) : ℝ) ≤ idealNorm yy.tiltData.T.Fb.X Jb w0 := by
    intro ψ hψ f hf
    rw [h4] at hf
    refine fractionNorm_le_of_mem_spanIn ψ (fractionNorm_le_one_of_isUnitBallPoint hψ (fun f hf => (hzc.2 f hf).1)) hTsub _ hc0 ?_ f hf
    rintro _ ⟨t, ht, rfl⟩
    exact hA _ (hPr'.1 ψ hψ) t (hTR t ht).2 (hTR t ht).1
  have hsncG : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt yy.A.boundaryIdeal R' := by
    rw [ProductPullbackNormAndSncPrincipal.isSimpleNormalCrossingsAt_iff_of_eq_spanIn_singleton h2]
    exact ProductPullbackNormAndSncPrincipal.isSncProdChartOfIsSnc_of_regularParamsAscend kb hC _ _ yy.ib yy.prod.β yy.prod.indep yy.prod.gen Ab h R' _ hAb hh h0 hR'A hgA
      ((ProductPullbackNormAndSncPrincipal.isSncAt_iff_of_eq_spanIn_singleton h1).1 hsnc)
  obtain ⟨C, -⟩ := hsncG
  have hPt : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsPoint R' := isPoint_of_mem_spec_productChart yy.ib yy.prod.β yy.prod.indep yy.prod.gen hAb hh h0 hR'A
  obtain ⟨τT, hT0, hTT, hTC⟩ := (hTP yy.A.K yy.A.boundaryIdeal R' hPt C).1 1
  have hcl : yy.A.idealNorm (prodPullbackIdeal yy Jb) ζ = idealNorm yy.tiltData.T.Fb.X Jb w0 :=
    ProductPullbackNormAndSncPrincipal.norm_pullbackIdeal_eq_idealNorm_of_liesOver yy Jb hJ ζ z τ hζ hzw hτ w0 hw0
  have hBallNormBound := hUniformBallGaussNormBound p O Vp yy.A.K yy.A.boundaryIdeal R' C τT z.1 ζ hPt hT0 hTT (hTC R'.one_mem) hzw hR'.2
    (h2 ▸ spanIn_singleton_subset hgR) (seminorm_ne_zero_of_mem_boundaryMonoid yy ζ z hζ hzw hR'.2 h2) (exists_lt_one_seminorm_le_of_mem_boundaryIdeal yy z hgR h2 (le_support_and_seminorm_le_one_of_hasCenter hzw hR'.2))
  refine ⟨R', hR'.1, hR'.2, C, τT, hT0, hTT, fun f hf => ?_⟩
  have hfR : f ∈ R' := by
    rw [h4] at hf
    exact (ProductPullbackNormAndSncPrincipal.mem_and_globalSeminorm_le_of_mem_spanIn ζ hR'.2 hTsub 1 zero_le_one
      (fun s hs => (hR'.2.2 s (hTsub hs)).1) f hf).1
  show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ (τT f) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm yy.A.F.X (prodPullbackIdeal yy Jb) ζ
  have hg := hBallNormBound.2 ⟨f, hfR⟩ _ (fun ψ hψ => by
    obtain ⟨hf', hb⟩ := hB ψ hψ f hf
    exact hb)
  rw [show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm yy.A.F.X (prodPullbackIdeal yy Jb) ζ = _ from hcl]
  exact hg

end

end IdealNormComparison

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
