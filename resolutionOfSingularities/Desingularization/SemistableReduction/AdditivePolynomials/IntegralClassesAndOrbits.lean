import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AdditivePolynomials.ReductionSetup
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AffinoidFrames MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

def PreservesSupNorm {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P] {n : ℕ}
    (Φ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (g : P ≃ₐ[k] P) : Prop :=
  ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → K), Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • Φ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Φ (h s))

variable (k : Type u) [Field k] (p : ℕ)

def NormalizedCoordsOrthonormalPBasis : Prop := ForallLevel k p .top fun {_ P _ _ _ _ _ η _ t j hj} _ s Y => j = s →
  ∃ z : Fin j → Y.T.K', Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z ∧
    ∀ m, (z m : P) = η (t (Fin.castLE hj m)) / Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) - 1

def ExistsNonconstantIntegralClass : Prop := ForallLevel k p .top fun {K P _ _ _ _ _ _ n _ j _} _ s Y => j = s → j < n →
  ∀ (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F), Δ.IsWound →
    ∃ (r : ℕ) (c : Fin r → P) (h : Fin r → K), Desingularization.NonarchimedeanAnalysis.supNorm (∑ a, c a • Y.T.Φ (h a)) ≤ 1 ∧
      CoeffsNormLeOne (∑ a, c a • Y.T.H.ex ⟨h a, trivial⟩) ∧
      ∃ I, I ≠ 0 ∧ ‖coeff I (∑ a, c a • Y.T.H.ex ⟨h a, trivial⟩)‖ = 1

def FiniteResiduesOfOrbit : Prop := ForallLevel k p .top fun {K P _ _ _ _ _ η _ t j hj} _ s Y => j = s →
  ∀ (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F), Y.T.toTangentSetting.OrthonormalPreserved → Δ.IsWound →
    ∀ Γ : Subgroup (P ≃ₐ[k] P), (∀ g ∈ Γ, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ PreservesSupNorm Y.T.Φ g ∧
      ∀ m : Fin j, g (η (t (Fin.castLE hj m))) = η (t (Fin.castLE hj m))) →
    ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → K), Desingularization.NonarchimedeanAnalysis.supNorm (∑ a, c a • Y.T.Φ (h a)) ≤ 1 →
      ∃ T : Finset P, ∀ g ∈ Γ, ∃ x ∈ T, ‖∑ a, g (c a) * η (h a) - x‖ < 1

def GenericPointsReachable : Prop := ForallValuedFieldPoint k fun {K P _ _ _ _ _} _ η => ∀ (n j m : ℕ) (T : HullSetting p η n 0 j m),
  T.toTangentSetting.OrthonormalPreserved → ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, Desingularization.NonarchimedeanAnalysis.IsRestricted f → CoeffsNormLeOne f → (∃ I, I ≠ 0 ∧ ‖coeff I f‖ = 1) →
    ∀ S : Finset P, ∃ (z : Fin m → P) (g : P ≃ₐ[k] P), (∀ l, ‖z l‖ ≤ 1) ∧ Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ PreservesSupNorm T.Φ g ∧
      (∀ h : K, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum z (T.H.ex ⟨h, trivial⟩)) ∧ ∀ x ∈ S, 1 ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f - x‖

end Desingularization.SemistableReduction.AdditivePolynomials
