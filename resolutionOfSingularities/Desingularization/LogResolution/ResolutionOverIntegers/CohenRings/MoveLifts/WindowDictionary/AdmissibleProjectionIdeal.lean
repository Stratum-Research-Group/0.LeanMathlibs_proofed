import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NormOfPullbackToTiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltCorrespondenceConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace TiltIdealCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductPullbackNormAndSncPrincipal in
theorem projIdealIsAdmissible (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] :
    ProjIdealIsAdmissible p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy Jb hJ hJinv hJc
  classical
  obtain ⟨-, -, -, -, -, -, -, h7, -, -, -, -, -, -, hAAb, hInvAAb, hXeq, -, -, -, -, -, hloc, -⟩ := yy.tiltData.clauses
  have hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing kb
  have hG := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := kb) hB
  have hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := kb) hB hG
  have hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties (k := kb) hB hG hV
  have hAI : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealSheafProperties kb := @Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.idealSheafProperties kb _ _
  have hspec : spec yy.tiltData.AAb ⊆ yy.tiltData.T.Fb.X := by rw [hXeq]
  obtain ⟨S1, -, hS1A, ⟨f1, hf1, hf10⟩, hS1⟩ := hJ _ hAAb hspec
  obtain ⟨S2, hS2A, hS2h, hS2⟩ := hJinv _ hAAb hInvAAb hspec
  have hpt : ∀ R ∈ yy.A.F.X, ∀ S ⊆ (yy.tiltData.AAb : Set yy.tiltData.Kb),
      (∀ R ∈ spec yy.tiltData.AAb, Jb R = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S) →
      prodPullbackIdeal yy Jb R = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R (yy.ib '' S) := by
    intro R hR S _ hS
    have hRc := comap_mem_tiltFrame_space yy hR
    have hRcA : R.comap yy.ib ∈ spec yy.tiltData.AAb := by rw [← hXeq]; exact hRc
    show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R (yy.ib '' Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback _ Jb (R.comap yy.ib)) = _
    rw [hI.pull_self yy.tiltData.T.Fb.var hJ hRc, hS _ hRcA, spanIn_image_spanIn_comap]
  have hsub : ∀ i, ∀ S ⊆ (yy.tiltData.AAb : Set yy.tiltData.Kb), yy.ib '' S ⊆ (yy.D.A i : Set yy.A.K) := by
    intro i S hSA
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨g, hb, -, -, -, hRb, -⟩, -⟩ := hloc _ (yy.prod.tiltChart_mem i)
    rw [yy.prod.A_eq i]
    have hxR : x ∈ (yy.prod.tiltChart i).Rb := by
      rw [hRb]; exact Algebra.subset_adjoin (Or.inl (hSA hx))
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hxR, rfl⟩))
  have hIdl : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCoherentIdeal yy.A.space (prodPullbackIdeal yy Jb) := by
    apply hAI.loc
    intro R hR
    obtain ⟨i, hi⟩ := yy.D.cover R hR
    refine ⟨yy.D.A i, yy.ib '' S1, (yy.D.chart i).1, hi,
      ⟨hsub i S1 hS1A, fun R' hR' => hpt R' ((yy.D.chart i).2 hR') S1 hS1A hS1⟩, yy.ib f1, ⟨f1, hf1, rfl⟩, ?_⟩
    exact (map_ne_zero_iff _ yy.ib.toRingHom.injective).2 hf10
  have hInv : yy.A.F.G.IsHomogeneousIdeal yy.A.space (prodPullbackIdeal yy Jb) := by
    apply hAI.inv_loc
    intro R hR
    obtain ⟨i, hi⟩ := yy.D.cover R hR
    refine ⟨yy.D.A i, yy.ib '' S2, (yy.D.chart i).1, (yy.prod.graded i).1, hi,
      And.intro (hsub i S2 hS2A) (fun R' hR' => hpt R' ((yy.D.chart i).2 hR') S2 hS2A hS2), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨l, hl⟩ := hS2h x hx
    exact Exists.intro _ (yy.prod.G_eq l x hl)
  have hCos : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCosupportedIn yy.A.space (prodPullbackIdeal yy Jb) yy.A.boundaryIdeal := by
    intro R hR f hf
    have hRc := comap_mem_tiltFrame_space yy hR
    have hgR : yy.ib (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ∈ R := BoundaryMonomialIdeal.monomialGenerator_mem yy _ hR
    have hf' : f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {yy.ib (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a)} :=
      BoundaryMonomialIdeal.boundaryIdeal_le_span_monomialGenerator_exponent yy f hf
    have hgπ : (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ∈
        Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π (R.comap yy.ib) := by
      rw [h7 _ hRc]; exact Submodule.subset_span rfl
    obtain ⟨-, n, hn⟩ := hJc _ hRc hgπ
    have hmem : (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ^ n ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback yy.tiltData.T.Fb.X Jb (R.comap yy.ib) := by
      unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback
      unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn at hn ⊢
      refine Submodule.span_mono ?_ hn
      intro x hx
      exact ⟨_, hRc, ⟨le_rfl, subset_rfl⟩, hx⟩
    have hgn : yy.ib ((∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ^ n) ∈ prodPullbackIdeal yy Jb R := by
      show _ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R (yy.ib '' Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback _ Jb (R.comap yy.ib))
      exact Submodule.subset_span ⟨_, hmem, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf'
    refine ⟨by rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hgR, n, ?_⟩
    rw [smul_pow, ← map_pow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hgn)
  exact ⟨hIdl, hInv, hCos⟩

end TiltIdealCorrespondence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
