import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.DominationLocalRings
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace StalkSubalgebras

theorem one_not_mem_spanIn_of_subset_maximalIdeal {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K)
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

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

instance instIsLocalRingStalkSubalgebra (x : S) : IsLocalRing (M.stalkSubalgebra x) :=
  IsLocalRing.of_surjective' (VarietyCharts.stalkEquiv M x).toRingHom (VarietyCharts.stalkEquiv M x).surjective

end StalkSubalgebras

open Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.StalkSubalgebras

theorem modelPointIsLocal (k : Type u) [Field k] : ModelPointIsLocal k := by
  intro K _ _ S _ M x
  exact mem_spec_self_of_isLocalRing (M.stalkSubalgebra x)

theorem modelPointDominatedUnique_of_eqOfValuationRingDominates (k : Type u) [Field k] (hSep : EqOfValuationRingDominates k) : ModelPointDominatedUnique k := by
  intro K _ _ S _ M O x y hO hx hy
  have := isLocalRing_of_mem_spec O hO
  obtain ⟨V, hV, hVDominatesO⟩ := exists_valuationSubalgebra_dominates O
  exact hSep K S M x y V hV (dominates_trans hVDominatesO hx) (dominates_trans hVDominatesO hy)

theorem StalkSubalgebras.stalkSubalgebra_injective (k : Type u) [Field k] (hSep : EqOfValuationRingDominates k) {K : Type u} [Field K] [Algebra k K]
    {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K) : Function.Injective M.stalkSubalgebra := by
  intro x y h
  exact modelPointDominatedUnique_of_eqOfValuationRingDominates k hSep K S M (M.stalkSubalgebra x) x y (modelPointIsLocal k K S M x) (dominates_refl _)
    (h ▸ dominates_refl _)

theorem notMemSupportOfOneMemIdeal_of_eqOfValuationRingDominates (k : Type u) [Field k] (hSep : EqOfValuationRingDominates k) : NotMemSupportOfOneMemIdeal k := by
  intro K _ _ S _ M I x h1 hx
  obtain ⟨x', hx', h1⟩ := h1
  obtain rfl := StalkSubalgebras.stalkSubalgebra_injective k hSep M hx'
  refine one_not_mem_spanIn_of_subset_maximalIdeal (M.stalkSubalgebra x') _ ?_ h1
  intro f hf
  simp only [Set.mem_iUnion, Set.mem_image] at hf
  obtain ⟨U, hxU, a, ha, rfl⟩ := hf
  refine ⟨(VarietyCharts.stalkEquiv M x' ((S.presheaf.germ (U : S.Opens) x' hxU).hom a)).2, ?_⟩
  show VarietyCharts.stalkEquiv M x' ((S.presheaf.germ (U : S.Opens) x' hxU).hom a) ∈ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff, ← Scheme.mem_basicOpen]
  exact (Scheme.mem_zeroLocus_iff _ _ x').mp ((Scheme.IdealSheafData.mem_support_iff.mp hx) U) a ha

theorem isCompatibleComp (k : Type u) [Field k] : IsCompatibleComp k := by
  intro K _ _ S S' S'' _ _ _ M M' M'' f g hf hg x'' a
  have h1 := hg x'' ((f.stalkMap (g.base x'')).hom a)
  have h2 := hf (g.base x'') a
  rw [Scheme.Hom.stalkMap_comp]
  exact h1.trans h2

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
