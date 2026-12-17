import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.RegularStalks
import Desingularization.SemistableReduction.FunctionFieldModels.ValuationSubalgebraDomination
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

namespace LocalStalkSubalgebra

theorem one_not_mem_spanIn_of_mem_maximalIdeal {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K)
    [IsLocalRing R] (T : Set K)
    (hT : ∀ f ∈ T, ∃ hf : f ∈ R, (⟨f, hf⟩ : R) ∈ IsLocalRing.maximalIdeal R) : (1 : K) ∉ Desingularization.LogRegularModels.spanIn R T := by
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

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)

instance instIsLocalRingStalkSubalgebra (x : S) : IsLocalRing (M.stalkSubalgebra x) :=
  IsLocalRing.of_surjective' (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkEquiv M x).toRingHom (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkEquiv M x).surjective

end LocalStalkSubalgebra

open Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.LocalStalkSubalgebra Desingularization.SemistableReduction.SchemeModels.StalkSubalgebras

theorem localRingMemSpec (k : Type u) [Field k] : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.LocalRingMemSpec k := by
  intro K _ _ S _ M x
  exact Desingularization.SemistableReduction.SchemeModels.StalkSubalgebras.mem_spec_self (M.stalkSubalgebra x)

theorem dominatedPointUnique_of_valuationDominatedPointUnique (k : Type u) [Field k] (hSep : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationDominatedPointUnique k) : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatedPointUnique k := by
  intro K _ _ S _ M O x y hO hx hy
  have := Desingularization.SemistableReduction.SchemeModels.StalkSubalgebras.isLocalRing_of_mem_spec O hO
  obtain ⟨V, hV, hDominates⟩ := Desingularization.SemistableReduction.SchemeModels.StalkSubalgebras.exists_valuationSubalgebra_dominates O
  exact hSep K S M x y V hV (Desingularization.SemistableReduction.SchemeModels.StalkSubalgebras.dominates_trans hDominates hx) (Desingularization.SemistableReduction.SchemeModels.StalkSubalgebras.dominates_trans hDominates hy)

theorem LocalStalkSubalgebra.stalkSubalgebra_injective (k : Type u) [Field k] (hSep : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationDominatedPointUnique k) {K : Type u} [Field K] [Algebra k K]
    {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) : Function.Injective M.stalkSubalgebra := by
  intro x y h
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.dominatedPointUnique_of_valuationDominatedPointUnique k hSep K S M (M.stalkSubalgebra x) x y (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.localRingMemSpec k K S M x) (Desingularization.SemistableReduction.SchemeModels.StalkSubalgebras.dominates_refl _)
    (h ▸ Desingularization.SemistableReduction.SchemeModels.StalkSubalgebras.dominates_refl _)

theorem notMemSupportOfOneMemIdeal_of_valuationDominatedPointUnique (k : Type u) [Field k] (hSep : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ValuationDominatedPointUnique k) : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NotMemSupportOfOneMemIdeal k := by
  intro K _ _ S _ M I x h1 hx
  obtain ⟨x', hx', h1⟩ := h1
  obtain rfl := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.LocalStalkSubalgebra.stalkSubalgebra_injective k hSep M hx'
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.LocalStalkSubalgebra.one_not_mem_spanIn_of_mem_maximalIdeal (M.stalkSubalgebra x') _ ?_ h1
  intro f hf
  simp only [Set.mem_iUnion, Set.mem_image] at hf
  obtain ⟨U, hxU, a, ha, rfl⟩ := hf
  refine ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkEquiv M x' ((S.presheaf.germ (U : S.Opens) x' hxU).hom a)).2, ?_⟩
  show Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.StalkFunctionField.stalkEquiv M x' ((S.presheaf.germ (U : S.Opens) x' hxU).hom a) ∈ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff, ← Scheme.mem_basicOpen]
  exact (Scheme.mem_zeroLocus_iff _ _ x').mp ((Scheme.IdealSheafData.mem_support_iff.mp hx) U) a ha

end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
