import Desingularization.SemistableReduction.FunctionFieldModels.ValuationSubalgebraDomination
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRing
import Desingularization.SemistableReduction.SchemeModels.DominationPredicates
import Desingularization.Statements
import Desingularization.SemistableReduction.SchemeModels.DominationPredicates
import Desingularization.SemistableReduction.SchemeModels.ModelProperties

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

namespace StalkSubalgebras

theorem one_not_mem_spanIn {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K)
    [IsLocalRing R] (T : Set K)
    (hT : ∀ f ∈ T, ∃ hf : f ∈ R, (⟨f, hf⟩ : R) ∈ IsLocalRing.maximalIdeal R) : (1 : K) ∉ _root_.Desingularization.LogRegularModels.spanIn R T := by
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

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

end StalkSubalgebras

open StalkSubalgebras

theorem isLocalRing_stalkSubalgebra (k : Type u) [Field k] : StalkSubalgebraMemSpecSelf k := by
  intro K _ _ S _ M x
  exact mem_spec_self (M.stalkSubalgebra x)

theorem dominated_point_unique (k : Type u) [Field k] (hSep : EqOfDominatedByValuationRing k) : DominationDeterminesPoint k := by
  intro K _ _ S _ M O x y hO hx hy
  have := isLocalRing_of_mem_spec O hO
  obtain ⟨V, hV, hVO⟩ := exists_valuationSubalgebra_dominates O
  exact hSep K S M x y V hV (dominates_trans hVO hx) (dominates_trans hVO hy)

theorem StalkSubalgebras.stalkSubalgebra_injective (k : Type u) [Field k] (hSep : EqOfDominatedByValuationRing k) {K : Type u} [Field K] [Algebra k K]
    {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K) : Function.Injective M.stalkSubalgebra := by
  intro x y h
  exact dominated_point_unique k hSep K S M (M.stalkSubalgebra x) x y (isLocalRing_stalkSubalgebra k K S M x) (dominates_refl _)
    (h ▸ dominates_refl _)

theorem ideal_eq_top (k : Type u) [Field k] (hSep : EqOfDominatedByValuationRing k) : NotMemSupportOfOneMemIdeal k := by
  intro K _ _ S _ M I x h1 hx
  obtain ⟨x', hx', h1⟩ := h1
  obtain rfl := StalkSubalgebras.stalkSubalgebra_injective k hSep M hx'
  refine _root_.Desingularization.SemistableReduction.SchemeModels.StalkSubalgebras.one_not_mem_spanIn (M.stalkSubalgebra x') _ ?_ h1
  intro f hf
  simp only [Set.mem_iUnion, Set.mem_image] at hf
  obtain ⟨U, hxU, a, ha, rfl⟩ := hf
  refine ⟨(AffineCharts.stalkEquivStalkSubalgebra M x' ((S.presheaf.germ (U : S.Opens) x' hxU).hom a)).2, ?_⟩
  show AffineCharts.stalkEquivStalkSubalgebra M x' ((S.presheaf.germ (U : S.Opens) x' hxU).hom a) ∈ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff, ← Scheme.mem_basicOpen]
  exact (Scheme.mem_zeroLocus_iff _ _ x').mp ((Scheme.IdealSheafData.mem_support_iff.mp hx) U) a ha

theorem compatible_under_composition (k : Type u) [Field k] : CompatibilityClosedUnderComp k := by
  intro K _ _ S S' S'' _ _ _ M M' M'' f g hf hg x'' a
  have h1 := hg x'' ((f.stalkMap (g.base x'')).hom a)
  have h2 := hf (g.base x'') a
  rw [Scheme.Hom.stalkMap_comp]
  exact h1.trans h2
end Desingularization.SemistableReduction.SchemeModels

