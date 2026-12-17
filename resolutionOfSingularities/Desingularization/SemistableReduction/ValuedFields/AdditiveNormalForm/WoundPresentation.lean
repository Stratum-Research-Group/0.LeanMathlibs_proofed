import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.EndomorphismData
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AffineSemistableModels MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

def woundPresentation {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P] {n : ℕ}
    (Φ : K →ₐ[k] GlobalFrames.series n P) (g : P ≃ₐ[k] P) : Prop :=
  ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → K), Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, g (c s) • Φ (h s)) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • Φ (h s))

variable (k : Type u) [Field k] (p : ℕ)

def splittingCoordinates : Prop := ExistsChartDatumEverywhere k p .top fun {_ P _ _ _ _ _ η _ t j hj} _ s Y => j = s →
  ∃ z : Fin j → Y.T.K', IsOrthogonalBasis p z ∧
    ∀ m, (z m : P) = η (t (Fin.castLE hj m)) / Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) - 1

def constantEndomorphism : Prop := ExistsChartDatumEverywhere k p .top fun {K P _ _ _ _ _ _ n _ j _} _ s Y => j = s → j < n →
  ∀ (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F), Δ.IsWound →
    ∃ (r : ℕ) (c : Fin r → P) (h : Fin r → K), Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ a, c a • Y.T.Φ (h a)) ≤ 1 ∧
      IntegralityCondition (∑ a, c a • Y.T.H.ex ⟨h a, trivial⟩) ∧
      ∃ I, I ≠ 0 ∧ ‖coeff I (∑ a, c a • Y.T.H.ex ⟨h a, trivial⟩)‖ = 1

def linearEndomorphism : Prop := ExistsChartDatumEverywhere k p .top fun {K P _ _ _ _ _ η _ t j hj} _ s Y => j = s →
  ∀ (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F), Y.T.toReductionSetting.orthogonalComplement → Δ.IsWound →
    ∀ Γ : Subgroup (P ≃ₐ[k] P), (∀ g ∈ Γ, MemValueGroup g ∧ woundPresentation Y.T.Φ g ∧
      ∀ m : Fin j, g (η (t (Fin.castLE hj m))) = η (t (Fin.castLE hj m))) →
    ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → K), Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ a, c a • Y.T.Φ (h a)) ≤ 1 →
      ∃ T : Finset P, ∀ g ∈ Γ, ∃ x ∈ T, ‖∑ a, g (c a) * η (h a) - x‖ < 1

def genericTrace : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n j m : ℕ) (T : LiftedReductionData p η n 0 j m),
  T.toReductionSetting.orthogonalComplement → ∀ f : GlobalFrames.series m P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f → IntegralityCondition f → (∃ I, I ≠ 0 ∧ ‖coeff I f‖ = 1) →
    ∀ S : Finset P, ∃ (z : Fin m → P) (g : P ≃ₐ[k] P), (∀ l, ‖z l‖ ≤ 1) ∧ MemValueGroup g ∧ woundPresentation T.Φ g ∧
      (∀ h : K, g (η h) = evalAt z (T.H.ex ⟨h, trivial⟩)) ∧ ∀ x ∈ S, 1 ≤ ‖evalAt z f - x‖

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
