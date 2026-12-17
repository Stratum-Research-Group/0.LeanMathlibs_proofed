import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDomination
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
namespace PullbackIdeal
open Desingularization.SemistableReduction.SchemeModels.Domination
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)

noncomputable def idealGermImages (I : S.IdealSheafData) (x : S) : Set K :=
  ⋃ U : S.affineOpens, ⋃ h : x ∈ (U : S.Opens),
    (fun a => M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x h).hom a))) '' (I.ideal U : Set Γ(S, U))

theorem stalkSubalgebra_injective (hPL : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.LocalRingMemSpec k) (hDU : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatedPointUnique k) {x y : S} (h : M.stalkSubalgebra x = M.stalkSubalgebra y) : x = y :=
  hDU K S M (M.stalkSubalgebra x) x y (hPL K S M x) (Desingularization.SemistableReduction.SchemeModels.Domination.dominates_refl _) (by rw [← h]; exact Desingularization.SemistableReduction.SchemeModels.Domination.dominates_refl _)

theorem toIdealSheaf_stalkSubalgebra_eq_spanIn_idealGermImages (hinj : ∀ x y : S, M.stalkSubalgebra x = M.stalkSubalgebra y → x = y) (I : S.IdealSheafData) (x : S) :
    M.toIdealSheaf I (M.stalkSubalgebra x) = Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.PullbackIdeal.idealGermImages M I x) := by
  ext f
  constructor
  · rintro ⟨y, hy, hf⟩
    obtain rfl := hinj _ _ hy
    exact hf
  · intro hf
    exact ⟨x, rfl, hf⟩

end PullbackIdeal
end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
