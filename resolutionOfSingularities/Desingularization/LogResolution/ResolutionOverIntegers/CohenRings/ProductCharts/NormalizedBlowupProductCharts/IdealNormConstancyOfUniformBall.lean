import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.IdealNormEquality
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace IdealNormComparison

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
variable {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem idealNorm_eq_of_sees (hN : ProductPullbackNormAndSncPrincipal.NormalizedBlowupCommutesWithProjection kb) (hPr : ProductChartUniformBallOfGeneratorMem kb) (hUniformBallGaussNormBound : UniformBallGaussNormBound kb)
    (hTP : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint kb) (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (Ib Jb : IdealSheaf kb yy.tiltData.Kb) (hI : IsCoherentIdeal yy.tiltData.T.Fb.X Ib)
    (hIc : IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π)) (hJ : IsCoherentIdeal yy.tiltData.T.Fb.X Jb)
    (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : TiltPoint Vp kb yy.tiltData.Kb) (hζ : ζ ∈ yy.A.F.tube yy.A.space) (hzw : LiesOverSeminormPoint z.1 ζ)
    (hτ : TiltPointRestriction.IsRestriction yy.ib z.1 τ) {Rb : Subalgebra kb yy.tiltData.Kb} (hRb : IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb)
    (hsnc : IsSncAt (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) Rb) (hsee : yy.A.IsDominatedAt (prodPullbackIdeal yy Ib) (prodPullbackIdeal yy Jb) ζ) :
    ∀ (τ' : TiltPoint Vp kb yy.tiltData.Kb) (w wb : LocalSeminorm kb yy.tiltData.Kb), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.InTiltUnitBall (V := Vp) (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π)
          (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ τ' → τ.LiesOver w → τ'.LiesOver wb →
          idealNorm yy.tiltData.T.Fb.X Jb wb = idealNorm yy.tiltData.T.Fb.X Jb w := by
  intro τ' w wb hT' hw hwb
  obtain ⟨_, _, _, hBW⟩ := id hstd.1
  have hWv : IsNormalVariety (normalizedBlowup yy.tiltData.T.Fb.X Ib) := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.normalizedBlowupProperties kb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.isFrobeniusFinite_of_frobeniusLiftBase hBW)).var yy.tiltData.T.Fb.var hI).1
  have hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties kb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties kb
  obtain ⟨R'', hR''n, hR''c, C, τ0, h00, hT0, hbd⟩ := hsee
  have hR'' : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCenterOnBlowup yy.A.F (prodPullbackIdeal yy Ib) ζ R'' := ⟨hR''n, hR''c⟩
  obtain ⟨hN1, -⟩ := hN p O Vp Λ red t KV F eqv V Tv r₀ om hstd yy Ib hI hIc ζ z τ hζ hzw hτ
  obtain ⟨hRbn, Ab, h, hAb, hgA, hh, h0, hR'A⟩ := hN1 R'' hR''
  obtain ⟨hRbW, w0, hw0, hw0c⟩ := hRb
  have hceq : R''.comap yy.ib = Rb :=
    hP.cen_uniq hWv hRbn hRbW (isCentredAt_of_liesOver (ProductPullbackNormAndSncPrincipal.liesOver_restrictPoint yy.ib hzw hτ) hw0
      (ProductPullbackNormAndSncPrincipal.hasCenterOn_restrictSeminormPoint_comap yy.ib ζ hR''c)) hw0c
  subst hceq
  obtain ⟨h1, h2, T, h3, h4, -⟩ := ProductPullbackNormAndSncPrincipal.pullback_eq_spanIn_monomial_at_normalizedBlowup yy Ib Jb hJ hR''n hRbn
  have hdom := exists_dominates_of_mem_normalizedBlowup hRbn
  have hgR : yy.ib (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ∈ R'' :=
    ((idealNorm_nonneg_and_le_of_mem_pullback yy.tiltData.T.Fb.var yy.tiltData.T.Fb.idl w0 hw0c hdom).2 _ (by rw [h1]; exact Submodule.subset_span rfl)).1
  have hPt : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsPoint R'' := isPoint_of_mem_spec_productChart yy.ib yy.prod.β yy.prod.indep yy.prod.gen hAb hh h0 hR'A
  obtain ⟨τ1, h10, hT1, hC1⟩ := (hTP yy.A.K yy.A.boundaryIdeal R'' hPt C).1 1
  have he : τ0 = τ1 := (hTP yy.A.K yy.A.boundaryIdeal R'' hPt C).2 τ0 τ1 h00 h10 (fun i => by rw [hT0.1 i, hT1.1 i])
    (fun i => by rw [hT0.2.1 i, hT1.2.1 i]) (fun i => by rw [hT0.2.2 i, hT1.2.2 i])
  have hCo : ∀ f ∈ R'', Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R'' : Set yy.A.K) (τ0 f) := by rw [he]; exact hC1 R''.one_mem
  have hBallNormBound := (hUniformBallGaussNormBound p O Vp yy.A.K yy.A.boundaryIdeal R'' C τ0 z.1 ζ hPt h00 hT0 hCo hzw hR''c
    (h2 ▸ spanIn_singleton_subset hgR) (seminorm_ne_zero_of_mem_boundaryMonoid yy ζ z hζ hzw hR''c h2) (exists_lt_one_seminorm_le_of_mem_boundaryIdeal yy z hgR h2 (le_support_and_seminorm_le_one_of_hasCenter hzw hR''c))).1
  obtain ⟨hle, ⟨-, w1, hw1, hw1c⟩, hφ⟩ := UnitBallPointExistence.exists_isUnitBallPoint_of_tubeUnit _ _ τ _ hWv ⟨hRbn, w0, hw0, hw0c⟩ τ' hT'
  have hzc := le_support_and_seminorm_le_one_of_hasCenter hzw hR''c
  have hPr' := hPr p O Vp yy.tiltData.Kb yy.A.K yy.ib yy.prod.β yy.prod.indep yy.prod.gen Ab h R''
    (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) yy.A.boundaryIdeal _ hAb hh h0 hR'A h1 hsnc h2 hgR z.1 τ hτ hzc.1 hzc.2
  obtain ⟨ψ, hψ, hψφ⟩ := hPr'.2 _ hφ
  have hval : ∀ g (hg : g ∈ R''.comap yy.ib), (fractionNorm Vp (ψ ⟨yy.ib g, hg⟩) : ℝ) = w1.v g := by
    intro g hg
    have e : ψ ⟨yy.ib g, hg⟩ = (ψ.comp (comapInclusion yy.ib R'')) ⟨g, hg⟩ := rfl
    rw [e, hψφ, hw1.2 g, seminorm_eq_fractionNorm_residueMap τ' (hle hg)]; rfl
  have hmem : ∀ g ∈ pullback yy.tiltData.T.Fb.X Jb (R''.comap yy.ib), yy.ib g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.space (prodPullbackIdeal yy Jb) R'' := by
    intro g hg
    rw [h4, ← ProductPullbackNormAndSncPrincipal.spanIn_image_spanIn_comap]
    exact Submodule.subset_span ⟨g, h3 ▸ hg, rfl⟩
  have hcl : yy.A.idealNorm (prodPullbackIdeal yy Jb) ζ = idealNorm yy.tiltData.T.Fb.X Jb w0 := ProductPullbackNormAndSncPrincipal.norm_pullbackIdeal_eq_idealNorm_of_liesOver yy Jb hJ ζ z τ hζ hzw hτ w0 hw0
  have hbd' : ∀ f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.space (prodPullbackIdeal yy Jb) R'', Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ (τ0 f) ≤ idealNorm yy.tiltData.T.Fb.X Jb w0 := by
    intro f hf; rw [← hcl]; exact hbd f hf
  have hbd1 := idealNorm_nonneg_and_le_of_mem_pullback yy.tiltData.T.Fb.var hJ w1 hw1c hdom
  have hup : idealNorm yy.tiltData.T.Fb.X Jb w1 ≤ idealNorm yy.tiltData.T.Fb.X Jb w0 := by
    obtain ⟨g1, hg1, he1⟩ := exists_mem_pullback_idealNorm_eq yy.tiltData.T.Fb.var hJ w1 hw1c hdom
    have hg1R := (hbd1.2 g1 hg1).1
    rw [he1, ← hval g1 hg1R]
    exact ((hBallNormBound ψ hψ ⟨yy.ib g1, hg1R⟩).1).trans (hbd' _ (hmem g1 hg1))
  have hlo : idealNorm yy.tiltData.T.Fb.X Jb w0 ≤ idealNorm yy.tiltData.T.Fb.X Jb w1 := by
    obtain ⟨g0, hg0, he0⟩ := exists_mem_pullback_idealNorm_eq yy.tiltData.T.Fb.var hJ w0 hw0c hdom
    have hg0R := ((idealNorm_nonneg_and_le_of_mem_pullback yy.tiltData.T.Fb.var hJ w0 hw0c hdom).2 g0 hg0).1
    have hv0 : ζ.v (yy.ib g0) = idealNorm yy.tiltData.T.Fb.X Jb w0 := by
      rw [ProductPullbackNormAndSncPrincipal.globalSeminorm_map_eq_seminorm_of_restriction yy.ib hzw hτ, ← hw0.2 g0, ← he0]
    have heqψ := (hBallNormBound ψ hψ ⟨yy.ib g0, hg0R⟩).2 (by rw [show ζ.v _ = _ from hv0]; exact hbd' _ (hmem g0 hg0))
    rw [← hv0, ← show (fractionNorm Vp (ψ ⟨yy.ib g0, hg0R⟩) : ℝ) = ζ.v (yy.ib g0) from heqψ, hval g0 hg0R]
    exact (hbd1.2 g0 hg0).2
  rw [idealNorm_eq_of_liesOver hwb hw1, idealNorm_eq_of_liesOver hw hw0]
  exact le_antisymm hup hlo

end

end IdealNormComparison

theorem seesIffIdealNormConstantAt_of_uniformBallBounds (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hN : ProductPullbackNormAndSncPrincipal.NormalizedBlowupCommutesWithProjection kb) (hC : ProductPullbackNormAndSncPrincipal.PartOfRegularSystemOfParametersAscends kb) (hPr : ProductChartUniformBallOfGeneratorMem kb)
    (hUniformBallGaussNormBound : UniformBallGaussNormBound kb) (hTP : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint kb) : TiltNormAgreementIffSeminormEq kb := by
  intro p _ O _ _ _ Vp Λ _ _ _ red mt t KV _ _ _ j F eqv V Tv r₀ om hstd yy Ib Jb hI hIc hJ hJc ζ z τ hζ hzw hτ hex
  obtain ⟨Rb, hRb, hsnc⟩ := hex
  exact ⟨IdealNormComparison.sees_of_idealNorm_eq hN hC hPr hUniformBallGaussNormBound hTP hstd yy Ib Jb hI hIc hJ ζ z τ hζ hzw hτ hRb hsnc,
    IdealNormComparison.idealNorm_eq_of_sees hN hPr hUniformBallGaussNormBound hTP hstd yy Ib Jb hI hIc hJ ζ z τ hζ hzw hτ hRb hsnc⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
