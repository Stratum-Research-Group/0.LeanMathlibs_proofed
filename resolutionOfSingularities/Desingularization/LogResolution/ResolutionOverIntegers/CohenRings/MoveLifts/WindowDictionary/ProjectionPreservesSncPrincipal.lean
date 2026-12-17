import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ProjectionOfNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SncOfProductChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace ProductPullbackNormAndSncPrincipal

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

def ProjectionPreservesNormAndSncPrincipal (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [CharP kb p]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (Ib Jb : IdealSheaf kb yy.tiltData.Kb), IsCoherentIdeal yy.tiltData.T.Fb.X Ib → IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
    IsCoherentIdeal yy.tiltData.T.Fb.X Jb → IsCosupportedIn yy.tiltData.T.Fb.X Jb (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
  ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : TiltPoint Vp kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ →
    TiltPointRestriction.IsRestriction yy.ib z.1 τ →
    (∀ wb : LocalSeminorm kb yy.tiltData.Kb, τ.LiesOver wb → yy.A.idealNorm (prodPullbackIdeal yy Ib) ζ = idealNorm yy.tiltData.T.Fb.X Ib wb) ∧
    ((∃ Rb, IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb ∧ IsSncAt (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) Rb ∧
        IsPrincipalAt (pullback yy.tiltData.T.Fb.X Jb) Rb) ↔
      ∃ R', Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCenterOnBlowup yy.A.F (prodPullbackIdeal yy Ib) ζ R' ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt yy.A.boundaryIdeal R' ∧
        Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.space (prodPullbackIdeal yy Jb)) R')

theorem productPullbackNormAndSncPrincipal_of_forall (h : ∀ (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb], ProjectionPreservesNormAndSncPrincipal kb) : ProductPullbackNormAndSncPrincipal.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om
  exact h kb p O Vp Λ red t KV F eqv V Tv r₀ om

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isSncAt_iff_of_eq_spanIn_singleton {π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {R : Subalgebra k K} {g : K} (h : π R = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g}) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt π R ↔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (fun R => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g}) R := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt
  rw [h]

theorem isSimpleNormalCrossingsAt_iff_of_eq_spanIn_singleton {π : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf k K} {R : Subalgebra k K} {g : K} (h : π R = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {g}) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt π R ↔ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt (fun R => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {g}) R := by
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt
  rw [h]
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
variable {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem pullback_eq_spanIn_monomial_at_normalizedBlowup (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (Ib Jb : IdealSheaf kb yy.tiltData.Kb) (hJ : IsCoherentIdeal yy.tiltData.T.Fb.X Jb)
    {R' : Subalgebra kb yy.A.K} (hR'n : R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalizedBlowup yy.A.space (prodPullbackIdeal yy Ib))
    (hRbn : R'.comap yy.ib ∈ normalizedBlowup yy.tiltData.T.Fb.X Ib) :
    pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π (R'.comap yy.ib) =
      spanIn (R'.comap yy.ib) {∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a} ∧
    yy.A.boundaryIdeal R' = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' {yy.ib (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a)} ∧
    ∃ T : Set yy.tiltData.Kb, pullback yy.tiltData.T.Fb.X Jb (R'.comap yy.ib) = spanIn (R'.comap yy.ib) T ∧
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.space (prodPullbackIdeal yy Jb) R' = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' (yy.ib '' T) ∧
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn R') = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn R' := by
  have hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing kb
  have hG := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := kb) hB
  have hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := kb) hB hG
  have hI0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties (k := kb) hB hG hV
  have hAB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties kb := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties kb
  have hAG := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.homogeneousDecomposition_of_spec (k := kb) hAB
  have hAI : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealSheafProperties kb := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.idealSheafProperties hAB hAG (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.varietyProperties_of_subalgebraSpecProperties (k := kb) hAB hAG)
  have h7 := yy.tiltData.clauses.2.2.2.2.2.2.2.1
  obtain ⟨R, hR, -, -, -, A', -, hR'A, hdom⟩ := hR'n
  have hlocR' : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R' := (hAB.spec_iff.1 hR'A).1
  obtain ⟨-, -, -, -, -, Ab0, -, hRbA, -⟩ := hRbn
  have hlocRb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra (R'.comap yy.ib) := (hB.spec_iff.1 hRbA).1
  obtain ⟨-, -, -, -, -, hRc, -, -, hπR⟩ := TiltSeminormPointsCoverOfMoveRefinement.exists_productChart_boundaryIdeal_eq_span_monomial yy hR
  have hdc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (R'.comap yy.ib) (R.comap yy.ib) := dominates_comap yy.ib hdom
  have hlocRc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra (R.comap yy.ib) := by
    obtain ⟨A, -, hRA, -⟩ := hV.pt yy.tiltData.T.Fb.var hRc
    exact (hB.spec_iff.1 hRA).1
  refine ⟨?_, ?_, ?_⟩
  · rw [hI0.pull_at yy.tiltData.T.Fb.var hRc hlocRb hdc, ← spanIn_spanIn_of_le hdc.1,
      ← hI0.pull_at yy.tiltData.T.Fb.var hRc hlocRc ⟨le_rfl, subset_rfl⟩, h7 _ hRc, spanIn_spanIn_of_le hdc.1]
  · show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π R' = _
    rw [hAI.pull_at yy.A.F.var hR hlocR' hdom, hπR, spanIn_image_spanIn_comap, Set.image_singleton, globalSpanIn_globalSpanIn_of_le hdom.1]
  · obtain ⟨T, -, -, hTR, hT⟩ := exists_finite_nonempty_spanIn_eq hV yy.tiltData.T.Fb.var hJ hRc
    refine ⟨T, ?_, ?_, hAB.nonU_add hlocR'⟩
    · rw [hI0.pull_at yy.tiltData.T.Fb.var hRc hlocRb hdc, hT, spanIn_spanIn_of_le hdc.1]
    · rw [hAI.pull_at yy.A.F.var hR hlocR' hdom]
      show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R (yy.ib '' pullback yy.tiltData.T.Fb.X Jb (R.comap yy.ib))) = _
      rw [hI0.pull_self yy.tiltData.T.Fb.var hJ hRc, hT, spanIn_image_spanIn_comap, globalSpanIn_globalSpanIn_of_le hdom.1]
end

theorem projectionPreservesNormAndSncPrincipal_of_isSncProdChartOfIsSnc (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hN : NormalizedBlowupCommutesWithProjection kb) (hS : TiltSeminormPointsCoverOfMoveRefinement.IsSncProdChartOfIsSnc kb)
    (hD : SncDescendsFromProductChart kb) : ProjectionPreservesNormAndSncPrincipal kb := by
  intro p _ O _ _ _ Vp Λ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy Ib Jb hI hIc hJ hJc ζ z τ hζ hzw hτ
  refine ⟨fun wb hwb => norm_pullbackIdeal_eq_idealNorm_of_liesOver yy Ib hI ζ z τ hζ hzw hτ wb hwb, ?_⟩
  obtain ⟨hN1, hN2⟩ := hN p O Vp Λ red t KV F eqv V Tv r₀ om hstd yy Ib hI hIc ζ z τ hζ hzw hτ
  have key : ∀ R', Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCenterOnBlowup yy.A.F (prodPullbackIdeal yy Ib) ζ R' →
      (IsSncAt (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) (R'.comap yy.ib) ↔ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt yy.A.boundaryIdeal R') ∧
      (IsPrincipalAt (pullback yy.tiltData.T.Fb.X Jb) (R'.comap yy.ib) ↔
        Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.space (prodPullbackIdeal yy Jb)) R') := by
    intro R' hR'
    obtain ⟨hRbn, Ab, h, hAb, hgA, hh, h0, hR'A⟩ := hN1 R' hR'
    obtain ⟨h1, h2, T, h3, h4, hadd⟩ := pullback_eq_spanIn_monomial_at_normalizedBlowup yy Ib Jb hJ hR'.1 hRbn
    refine ⟨?_, ?_⟩
    · rw [isSncAt_iff_of_eq_spanIn_singleton h1, isSimpleNormalCrossingsAt_iff_of_eq_spanIn_singleton h2]
      exact ⟨hS _ _ yy.ib yy.prod.β yy.prod.indep yy.prod.gen Ab h R' _ hAb hh h0 hR'A hgA,
        hD _ _ yy.ib yy.prod.β yy.prod.indep yy.prod.gen Ab h R' _ hAb hh h0 hR'A hgA⟩
    · unfold IsPrincipalAt Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt
      rw [h3, h4]
      constructor
      · rintro ⟨g0, hg0⟩
        exact ⟨yy.ib g0, by rw [← spanIn_image_spanIn_comap, hg0, spanIn_image_spanIn_comap, Set.image_singleton]⟩
      · rintro ⟨u, hu⟩
        exact exists_spanIn_comap_eq_singleton_of_principal yy.ib hadd hu
  constructor
  · rintro ⟨Rb, hRb, hsnc, hpr⟩
    obtain ⟨R', hR', rfl⟩ := hN2 Rb hRb
    exact ⟨R', hR', (key R' hR').1.1 hsnc, (key R' hR').2.1 hpr⟩
  · rintro ⟨R', hR', hsnc, hpr⟩
    exact ⟨R'.comap yy.ib, ⟨(hN1 R' hR').1, restrictSeminormPoint yy.ib ζ, liesOver_restrictPoint yy.ib hzw hτ, hasCenterOn_restrictSeminormPoint_comap yy.ib ζ hR'.2⟩,
      (key R' hR').1.2 hsnc, (key R' hR').2.2 hpr⟩

end ProductPullbackNormAndSncPrincipal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
