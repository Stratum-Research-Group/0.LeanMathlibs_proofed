import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PullbackIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltIdealsWithPrescribedNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace ProductPullbackNormAndSncPrincipal

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

section
variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]

theorem spanIn_image_spanIn_comap (ib : Kb →ₐ[kb] K) {R : Subalgebra kb K} {S : Set Kb} :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R (ib '' Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R.comap ib) S) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R (ib '' S) := by
  apply Set.Subset.antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    change y ∈ Submodule.span (R.comap ib) S at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have hc : ib (c • x) = (⟨ib c, c.2⟩ : R) • ib x := map_mul ib (c : Kb) x
      rw [hc]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono (fun x hx => Submodule.subset_span hx))
end

theorem tiltNorm_eq_idealNorm_of_liesOver {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
    {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb]
    {τ : TiltPoint Vp kb Kb} {w : LocalSeminorm kb Kb} (h : τ.LiesOver w) (W : PointSpace kb Kb) (J : IdealSheaf kb Kb) :
    TiltSncPrincipalIffOfMoveRefinement.idealNorm W J τ = idealNorm W J w := by
  have hc : ∀ R, TiltSncPrincipalIffOfMoveRefinement.IsTiltCenter τ R ↔ w.IsCentredAt R := fun R => by
    unfold TiltSncPrincipalIffOfMoveRefinement.IsTiltCenter LocalSeminorm.IsCentredAt
    rw [h.1]
    simp only [h.2]
  unfold TiltSncPrincipalIffOfMoveRefinement.idealNorm idealNorm
  congr 1
  ext t
  simp only [hc, h.2]

theorem idealNorm_pullback_tiltFrame : TiltSupremumLiftsOfMoveRefinement.ExistsPullbackIdealNormEq.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy Jb hJ hJinv hJc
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
  refine ⟨prodPullbackIdeal yy Jb, hIdl, hInv, hCos, fun z ζ τ hζ hzw hτ => ?_⟩
  rw [norm_pullbackIdeal_eq_idealNorm_of_liesOver yy Jb hJ ζ z τ hζ hzw hτ (restrictSeminormPoint yy.ib ζ) (liesOver_restrictPoint yy.ib hzw hτ)]
  exact (tiltNorm_eq_idealNorm_of_liesOver (liesOver_restrictPoint yy.ib hzw hτ) _ _).symm

end ProductPullbackNormAndSncPrincipal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
