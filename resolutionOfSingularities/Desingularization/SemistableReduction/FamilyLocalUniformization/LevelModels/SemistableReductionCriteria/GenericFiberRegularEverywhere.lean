import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.RegularFunctionFieldModels
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.NormalizedBlowupCoherentIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.LocalToGlobalSemistability.ComponentwiseGluing
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedVarietySpace
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def ExistsRegularComponentModels : Prop :=
  ∀ (k : Type u) [Field k] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O]
    (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb), Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
      Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) →
      ∃ (h : ℕ) (K : Fin h → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Algebra g.Eb (K i))
        (G : Fin h → Scheme.{u}) (_ : ∀ i, IsIntegral (G i)) (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
        (γ : ∀ i, G i ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))),
        (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) ∧ IsIso (Limits.Sigma.desc γ) ∧
        (∀ i, (Mg i).s = γ i ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) ∧
        ∀ i, ∀ x : G i, IsRegularLocalRing ((G i).presheaf.stalk x)

theorem isIntegrallyClosed_and_good_of_isRegularLocalRing (k : Type u) [Field k] [IsAlgClosed k] (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (h : ∀ x : S, IsRegularLocalRing (S.presheaf.stalk x)) :
    (∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) ∧ ∀ x, Desingularization.LogRegularModels.IsLogRegular (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.unitIdealSheaf k K) (M.stalkSubalgebra x) := by
  have hr : ∀ x, IsRegularLocalRing (M.stalkSubalgebra x) := fun x => ((Desingularization.SemistableReduction.SchemeModels.stalkRegularIntegrallyClosedIff k K S M x).1).1 (h x)
  have hn : ∀ x, IsIntegrallyClosed (M.stalkSubalgebra x) := fun x => Desingularization.SemistableReduction.SchemeModels.isIntegrallyClosed_of_isRegular k K S M x (hr x)
  have hV := Desingularization.SemistableReduction.SchemeModels.isVarietySpaceOfIntegrallyClosed_of_subalgebraSpectrumProperties k (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) K S M hn
  exact ⟨hn, fun x => Desingularization.SemistableReduction.SchemeModels.goodOfRegularUnitIdeal_of_sncIffRegularParameters k (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters k) K M.spaceOfStalks (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.unitIdealSheaf k K) hV (M.stalkSubalgebra x) ⟨x, rfl⟩ (hr x)
    (one_mem (M.stalkSubalgebra x))⟩

theorem existsComponentFunctionFieldForms_of_regularEverywhere (h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsRegularComponentModels.{u}) (h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalLogCoordinatesTransfer.{u}) (h4 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsIntegralModelsOfComponents.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsComponentFunctionFieldForms.{u} := by
  intro p _ k _ _ _ O _ _ _ _ g ι hft hg hR X₀ f _ _ _ _ hsm
  obtain ⟨h, K, iF, iA, G, iG, Mg, γ, hF, hiso, hs, hreg⟩ := h1 k O g ι hg X₀ f hsm
  have hgood := fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isIntegrallyClosed_and_good_of_isRegularLocalRing g.Eb (K i) (G i) (Mg i) (hreg i)
  obtain ⟨X, L₁, hV, hhor, hD⟩ := h4 p k O g ι hft hg hR X₀ f h K G Mg γ hF hiso hs (fun i => (hgood i).1)
  refine ⟨h, K, iF, iA, X, L₁, hF, hV, fun i R hRX hv => ?_, hD⟩
  obtain ⟨x, hx⟩ := hhor i R hRX hv
  exact h3 k g (K i) R ((Mg i).stalkSubalgebra x) hx ((hgood i).2 x)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
