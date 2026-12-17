import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltSeminormPointsCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.DimensionFormula
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TiltSeminormPointsCoverOfMoveRefinement

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem radicalIn_eq_of_one_mem {R : Subalgebra k K} {I : Set K} (h : (1 : K) ∈ I) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R I = {f | f ∈ R} := by
  ext f
  refine ⟨fun hf => hf.1, fun hf => ⟨hf, 0, ?_⟩⟩
  rw [pow_zero]
  exact Submodule.subset_span h

theorem one_mem_pullback {X : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.BirationalSpace k K} {π : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ X)
    (h : (1 : K) ∈ π R) : (1 : K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback X π R :=
  Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, h⟩

theorem isSimpleNormalCrossingsAt_pullback_of_one_mem {j : ℕ} (F : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusVarietyWithBoundary k K j) {R : Subalgebra k K} (hR : R ∈ F.X) (h : (1 : K) ∈ F.π R) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback F.X F.π) R := by
  obtain ⟨C⟩ := F.reg R hR h
  have h1 := one_mem_pullback hR h
  let C' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback F.X F.π R) :=
    { C with
      bdry := by
        obtain ⟨a₀, ha₀, hord, hrad⟩ := C.bdry
        exact ⟨a₀, ha₀, hord, by rw [radicalIn_eq_of_one_mem h1, ← hrad, radicalIn_eq_of_one_mem h]⟩ }
  exact ⟨C', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart.mem_monoid_iff_nonneg_of_one_mem C' h1⟩
end

def ModelIsSncOnBoundary : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD,
  ∀ R ∈ yy.A.space, (1 : yy.A.K) ∉ yy.A.F.π R → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt yy.A.boundaryIdeal R

theorem modelIsSnc_of_modelIsSncOnBoundary (h : ModelIsSncOnBoundary.{u}) : ModelIsSnc.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy R hR
  by_cases h1 : (1 : yy.A.K) ∈ yy.A.F.π R
  · exact isSimpleNormalCrossingsAt_pullback_of_one_mem yy.A.F hR h1
  · exact h p O Vp Λ kb red t KV F eqv V Tv r₀ om omD hstd yy R hR h1

end TiltSeminormPointsCoverOfMoveRefinement

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
