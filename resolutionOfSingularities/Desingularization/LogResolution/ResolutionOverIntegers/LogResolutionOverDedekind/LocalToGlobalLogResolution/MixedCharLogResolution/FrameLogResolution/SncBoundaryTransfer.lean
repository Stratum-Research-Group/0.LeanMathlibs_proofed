import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ReducedInverseImageSnc
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncIffRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]

theorem idealOfSheaf_point_subset (M : FunctionFieldModel S k K) (I : S.IdealSheafData) (x : S) : M.idealOfSheaf I (M.point x) ⊆ M.point x := by
  rintro f ⟨x', hx', hf⟩
  obtain rfl := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.point_injective M hx'
  refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.spanIn_subset ?_ hf
  intro g hg
  simp only [Set.mem_iUnion, Set.mem_image] at hg
  obtain ⟨V, hV, a, -, rfl⟩ := hg
  have hmem : ValuativeSeparation.stalkToField M x' ((S.presheaf.germ (V : S.Opens) x' hV).hom a) ∈ (M.point x' : Set K) := by
    rw [ValuativeSeparation.coe_point_eq_range_stalkToField]
    exact ⟨_, rfl⟩
  exact hmem

theorem pullback_idealOfSheaf_subset (M : FunctionFieldModel S k K) (I : S.IdealSheafData) (R : Subalgebra k K) :
    pullback M.pointSpace (M.idealOfSheaf I) R ⊆ R := by
  refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.spanIn_subset ?_
  rintro f ⟨_, ⟨y, rfl⟩, hd, hf⟩
  exact hd.1 (idealOfSheaf_point_subset M I y hf)

theorem pullback_idealOfSheaf_point [FaithfulSMul k K] (M : FunctionFieldModel S k K) (I : S.IdealSheafData) (x : S) :
    pullback M.pointSpace (M.idealOfSheaf I) (M.point x) = M.idealOfSheaf I (M.point x) := by
  have hDU := dominatesUniquePoint_of_valuationRingDominatesUniquePoint k (valuationRingDominatesUniquePoint k)
  have hset : {f | ∃ R ∈ M.pointSpace, Dominates (M.point x) R ∧ f ∈ M.idealOfSheaf I R} = M.idealOfSheaf I (M.point x) := by
    ext f
    constructor
    · rintro ⟨R, ⟨y, rfl⟩, hy, hf⟩
      obtain rfl := hDU K S M (M.point x) y x (pointIsLocal k K S M x) hy ⟨le_rfl, subset_rfl⟩
      exact hf
    · intro hf
      exact ⟨_, ⟨x, rfl⟩, ⟨le_rfl, subset_rfl⟩, hf⟩
  show spanIn (M.point x) {f | ∃ R ∈ M.pointSpace, Dominates (M.point x) R ∧ f ∈ M.idealOfSheaf I R} = _
  obtain ⟨V, hV⟩ := LogRegularFrames.exists_affineOpens_mem x
  rw [hset, idealOfSheaf_point M I V x hV, StrictNormalCrossings.spanIn_spanIn_of_le le_rfl]

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer
