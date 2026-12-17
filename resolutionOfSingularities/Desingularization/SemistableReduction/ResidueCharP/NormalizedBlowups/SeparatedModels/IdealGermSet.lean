import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.IntegralClosureOfIdeals.NormalizationMonotonicity
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace PullbackIdeal
open Desingularization.SemistableReduction.TerminalPresentations.Basics.Domination
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

noncomputable def idealGermSet (I : S.IdealSheafData) (x : S) : Set K :=
  ⋃ U : S.affineOpens, ⋃ h : x ∈ (U : S.Opens),
    (fun a => M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x h).hom a))) '' (I.ideal U : Set Γ(S, U))

theorem idealGermSet_subset (I : S.IdealSheafData) (x : S) : idealGermSet M I x ⊆ M.stalkSubalgebra x := by
  intro f hf
  simp only [idealGermSet, Set.mem_iUnion, Set.mem_image] at hf
  obtain ⟨U, hU, a, _, rfl⟩ := hf
  exact Algebra.subset_adjoin ⟨_, rfl⟩

theorem stalkSubalgebra_injective (hPL : LocalRingMemSpecSelf vk) (hDU : DominatingPointUnique vk) {x y : S} (h : M.stalkSubalgebra x = M.stalkSubalgebra y) : x = y :=
  hDU K S M (M.stalkSubalgebra x) x y (hPL K S M x) (dominates_refl _) (by rw [← h]; exact dominates_refl _)

theorem idealOfIdealSheaf_eq_span_idealGermSet (hinj : ∀ x y : S, M.stalkSubalgebra x = M.stalkSubalgebra y → x = y) (I : S.IdealSheafData) (x : S) :
    M.idealOfIdealSheaf I (M.stalkSubalgebra x) = span (M.stalkSubalgebra x) (idealGermSet M I x) := by
  ext f
  constructor
  · rintro ⟨y, hy, hf⟩
    obtain rfl := hinj _ _ hy
    exact hf
  · intro hf
    exact ⟨x, rfl, hf⟩

end PullbackIdeal
end Desingularization.SemistableReduction.BlowupModels
