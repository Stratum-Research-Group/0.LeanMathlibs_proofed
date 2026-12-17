import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.ValuationDomination
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace LocalPointDomination

theorem one_not_mem_spanIn_of_subset_maximalIdeal {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K)
    [IsLocalRing R] (T : Set K)
    (hT : ∀ f ∈ T, ∃ hf : f ∈ R, (⟨f, hf⟩ : R) ∈ IsLocalRing.maximalIdeal R) : (1 : K) ∉ spanIn R T := by
  intro h1
  let N : Submodule R K := Submodule.map (Algebra.linearMap R K) (IsLocalRing.maximalIdeal R)
  have hle : Submodule.span R T ≤ N := by
    rw [Submodule.span_le]
    intro f hf
    obtain ⟨hfR, hm⟩ := hT f hf
    exact ⟨⟨f, hfR⟩, hm, rfl⟩
  obtain ⟨m, hm, hm1⟩ := hle h1
  have hm1' : m = 1 := Subtype.ext hm1
  rw [hm1'] at hm
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr hm)

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

instance instIsLocalRingPoint (x : S) : IsLocalRing (M.point x) :=
  IsLocalRing.of_surjective' (StalkImageSubalgebra.stalkEquivPoint M x).toRingHom (StalkImageSubalgebra.stalkEquivPoint M x).surjective

end LocalPointDomination

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.LocalPointDomination

theorem pointIsLocal (k : Type u) [CommRing k] : PointIsLocal k := by
  intro K _ _ S _ M x
  exact mem_spec_self (M.point x)

theorem dominatedPointUnique_of_valuationDominatedPointUnique (k : Type u) [CommRing k] (hSep : ValuationDominatedPointUnique k) : DominatedPointUnique k := by
  intro K _ _ S _ M O x y hO hx hy
  have := isLocalRing_of_mem_spec_self O hO
  obtain ⟨V, hV, hVO⟩ := exists_valuationSubalgebra_dominates O
  exact hSep K S M x y V hV (dominates_trans hVO hx) (dominates_trans hVO hy)

theorem LocalPointDomination.point_injective (k : Type u) [CommRing k] (hSep : ValuationDominatedPointUnique k) {K : Type u} [Field K] [Algebra k K]
    {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K) : Function.Injective M.point := by
  intro x y h
  exact dominatedPointUnique_of_valuationDominatedPointUnique k hSep K S M (M.point x) x y (pointIsLocal k K S M x) (dominates_refl _)
    (h ▸ dominates_refl _)

theorem notMemSupportOfOneMem_of_valuationDominatedPointUnique (k : Type u) [CommRing k] (hSep : ValuationDominatedPointUnique k) : NotMemSupportOfOneMem k := by
  intro K _ _ S _ M I x h1 hx
  obtain ⟨x', hx', h1⟩ := h1
  obtain rfl := LocalPointDomination.point_injective k hSep M hx'
  refine one_not_mem_spanIn_of_subset_maximalIdeal (M.point x') _ ?_ h1
  intro f hf
  simp only [Set.mem_iUnion, Set.mem_image] at hf
  obtain ⟨U, hxU, a, ha, rfl⟩ := hf
  refine ⟨(StalkImageSubalgebra.stalkEquivPoint M x' ((S.presheaf.germ (U : S.Opens) x' hxU).hom a)).2, ?_⟩
  show StalkImageSubalgebra.stalkEquivPoint M x' ((S.presheaf.germ (U : S.Opens) x' hxU).hom a) ∈ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff, ← Scheme.mem_basicOpen]
  exact (Scheme.mem_zeroLocus_iff _ _ x').mp ((Scheme.IdealSheafData.mem_support_iff.mp hx) U) a ha

theorem functionFieldCompatibleComp (k : Type u) [CommRing k] : FunctionFieldCompatibleComp k := by
  intro K _ _ S S' S'' _ _ _ M M' M'' f g hf hg x'' a
  have h1 := hg x'' ((f.stalkMap (g.base x'')).hom a)
  have h2 := hf (g.base x'') a
  rw [Scheme.Hom.stalkMap_comp]
  exact h1.trans h2
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
