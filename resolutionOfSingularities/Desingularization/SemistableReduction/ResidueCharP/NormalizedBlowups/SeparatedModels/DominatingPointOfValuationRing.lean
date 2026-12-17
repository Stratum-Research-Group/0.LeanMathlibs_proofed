import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.StalkImage
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.LocalRingSpace
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

namespace Domination

theorem one_not_mem_span_of_mem_maximalIdeal {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (R : Subalgebra vk.integer K)
    [IsLocalRing R] (T : Set K)
    (hT : ∀ f ∈ T, ∃ hf : f ∈ R, (⟨f, hf⟩ : R) ∈ IsLocalRing.maximalIdeal R) : (1 : K) ∉ span R T := by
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

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

instance instIsLocalRingStalkSubalgebra (x : S) : IsLocalRing (M.stalkSubalgebra x) :=
  IsLocalRing.of_surjective' (StalkFunctionField.stalkEquiv M x).toRingHom (StalkFunctionField.stalkEquiv M x).surjective

theorem coe_stalkEquiv_apply (x : S) (a : S.presheaf.stalk x) : ((StalkFunctionField.stalkEquiv M x a : M.stalkSubalgebra x) : K) = M.φ ((stalkToFunctionField x).hom a) := rfl

theorem mem_maximalIdeal_of_coe_eq (x : S) (f : K) (y : M.stalkSubalgebra x) (h : (y : K) = f) (hy : y ∈ IsLocalRing.maximalIdeal (M.stalkSubalgebra x)) :
    ∃ hf : f ∈ M.stalkSubalgebra x, (⟨f, hf⟩ : M.stalkSubalgebra x) ∈ IsLocalRing.maximalIdeal (M.stalkSubalgebra x) := by
  subst h
  exact ⟨y.2, hy⟩

end Domination

open Desingularization.SemistableReduction.BlowupModels.Domination Desingularization.SemistableReduction.SchemeModels.StalkSubalgebras

theorem localRingMemSpecSelf (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : LocalRingMemSpecSelf vk := by
  intro K _ _ S _ M x
  exact mem_spec_self (M.stalkSubalgebra x)

theorem dominatingPointUnique_of_eqOfDominatedByValuationRing (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hSep : EqOfDominatedByValuationRing vk) : DominatingPointUnique vk := by
  intro K _ _ S _ M O x y hO hx hy
  have := isLocalRing_of_mem_spec O hO
  obtain ⟨V, hV, hVO⟩ := exists_valuation_dominates O
  exact hSep K S M x y V hV (dominates_trans hVO hx) (dominates_trans hVO hy)

theorem Domination.stalkSubalgebra_injective (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hSep : EqOfDominatedByValuationRing vk) {K : Type u} [Field K] [Algebra k K]
    {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K) : Function.Injective M.stalkSubalgebra := by
  intro x y h
  exact dominatingPointUnique_of_eqOfDominatedByValuationRing k hSep K S M (M.stalkSubalgebra x) x y (localRingMemSpecSelf k K S M x) (dominates_refl _)
    (h ▸ dominates_refl _)

theorem notMemSupportOfOneMemIdeal_of_eqOfDominatedByValuationRing (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hSep : EqOfDominatedByValuationRing vk) : NotMemSupportOfOneMemIdeal vk := by
  intro K _ _ S _ M I x h1 hx
  obtain ⟨x', hx', h1⟩ := h1
  obtain rfl := Domination.stalkSubalgebra_injective k hSep M hx'
  refine Desingularization.SemistableReduction.BlowupModels.Domination.one_not_mem_span_of_mem_maximalIdeal (M.stalkSubalgebra x') _ ?_ h1
  intro f hf
  simp only [Set.mem_iUnion, Set.mem_image] at hf
  obtain ⟨U, hxU, a, ha, rfl⟩ := hf
  have hc := Domination.coe_stalkEquiv_apply M x' ((S.presheaf.germ (U : S.Opens) x' hxU).hom a)
  have hm : StalkFunctionField.stalkEquiv M x' ((S.presheaf.germ (U : S.Opens) x' hxU).hom a) ∈ IsLocalRing.maximalIdeal (M.stalkSubalgebra x') := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff, ← Scheme.mem_basicOpen]
    exact (Scheme.mem_zeroLocus_iff _ _ x').mp ((Scheme.IdealSheafData.mem_support_iff.mp hx) U) a ha
  exact Domination.mem_maximalIdeal_of_coe_eq M x' _ _ hc hm

end Desingularization.SemistableReduction.BlowupModels
