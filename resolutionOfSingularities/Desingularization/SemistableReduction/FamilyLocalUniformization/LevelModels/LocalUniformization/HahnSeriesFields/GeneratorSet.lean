import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.GeneratorsOfPointOver
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.AutStableHenselizationNonempty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

def generatorSet (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (G₁ T : Set Ω) : Set Ω :=
  {y | ∃ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ G₁ ∧ Z.Qb f = y} ∪ Set.range (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z) ∪
    Set.range (Fin.append a Y.c) ∪ T

theorem extensionEmbedding_mem_adjoin_generatorSet (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {G₁ T : Set Ω} (hG₁ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) G₁ = Z.A₁)
    (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (hf : (f : Ω) ∈ Z.A₁) : Z.Qb f ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.generatorSet Z G₁ T) := by
  have hle : Z.A₁ ≤ ((Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.generatorSet Z G₁ T)).comap (Z.Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))).map ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) := by
    rw [← hG₁]
    refine Algebra.adjoin_le fun x hx => ?_
    have hxK : x ∈ K := Z.hA₁.1.le_restrictScalars (hG₁ ▸ Algebra.subset_adjoin hx)
    refine ⟨⟨x, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.le_adjoinParams_adjoinParams Z hxK⟩, Algebra.subset_adjoin ?_, rfl⟩
    exact Or.inl (Or.inl (Or.inl ⟨⟨x, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.le_adjoinParams_adjoinParams Z hxK⟩, hx, rfl⟩))
  obtain ⟨f', hf', e⟩ := hle hf
  have : f' = f := Subtype.ext e
  subst this
  exact hf'

theorem variables_mem_adjoin_generatorSet (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (G₁ T : Set Ω) (i : Fin (Z.m + 1)) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.generatorSet Z G₁ T) :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem append_mem_adjoin_generatorSet (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (G₁ T : Set Ω) (i : Fin (N + X.e)) :
    Fin.append a Y.c i ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.generatorSet Z G₁ T) :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem mem_adjoin_generatorSet_of_mem (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (G₁ T : Set Ω) {t : Ω} (ht : t ∈ T) : t ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.generatorSet Z G₁ T) :=
  Algebra.subset_adjoin (Or.inr ht)

variable {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω}

theorem exists_isHenselianFunction_of_mem_generatorSet [CompleteSpace Ω] [IsAlgClosed Ω] (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {g : Ω ≃ₐ[k] Ω} (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g)
    (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.ContainsPushedGenerators Y A) (hvA : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ A) (hdA : ∀ i, Fin.append a Y.c i ∈ A)
    {G₁ T : Set Ω} (hG₁ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) G₁ = Z.A₁)
    (hTrep : ∀ t ∈ T, ∃ F, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g t) :
    ∀ h ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.generatorSet Z G₁ T, ∃ F, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g h := by
  rintro h (((⟨f, hf, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ht)
  · have hC : (f : Ω) ∈ X.C₁.R := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.mem_firstChart_ring_of_mem_affineModel Z (hG₁ ▸ Algebra.subset_adjoin hf)
    let b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁ := ⟨⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₁ hC⟩, hC⟩
    exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.pullbackSecondExtensionTrue hA b, ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.isHenselianFunctionWithResidue_pullbackSecondExtensionTrue Z hA b⟩, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.aut_extensionEmbedding_eq_pullbackSecondExtensionTrue Z hA g hg.2.1 b f rfl).symm⟩
  · exact ⟨fun χ => χ ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, hvA i⟩, ⟨_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.apply_variables_of_isCompatibleIsometry Z hg i).symm⟩
  · exact ⟨fun χ => χ ⟨_, hdA i⟩, ⟨_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.apply_append_shiftVar_eq_of_isCompatibleIsometry hg i).symm⟩
  · exact hTrep h ht

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
