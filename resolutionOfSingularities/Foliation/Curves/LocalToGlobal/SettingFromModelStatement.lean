import Foliation.Curves.LocalToGlobal.HenselChartStatements
import Foliation.Curves.GlobalStep.VeryGoodAtOneMaximalIdealStatement
import Foliation.Curves.GlobalStep.GaloisQuotientBlowupStatement

universe u

namespace Foliation.Curves.LocalToGlobal

open Statement.CompleteModels GlobalStep

def ExistsSettingForValuation : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Desingularization.LogRegularModels.Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (hW : Desingularization.LogRegularModels.IsNormalVariety W) (β : Desingularization.LogRegularModels.IdealSheaf k K) (hβ : Desingularization.LogRegularModels.IsCoherentIdeal W β),
      Desingularization.LogRegularModels.IsCosupportedIn W β (Desingularization.LogRegularModels.pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) →
    ∀ w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints, w.R ≠ ⊤ → IsVeryGood D (spaceOfAffineCharts AX) W w.R →
      ∃ (Ω E : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : Algebra k Ω) (_ : Field E)
        (_ : Algebra k E) (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (ι : K →ₐ[k] E) (A₀ : Subalgebra k K)
        (b : Fin Ch.numIdealGenerators → K) (fπ l : K),
        S.IsStandard ∧ Ch.IsValid ∧

        (∀ x : E, x ∈ S.functionField ↔ ∃ a : K, ι a = x) ∧

        Desingularization.LogRegularModels.IsAffineChart A₀ ∧ Desingularization.LogRegularModels.spec A₀ ⊆ W ∧ (∃ R ∈ Desingularization.LogRegularModels.spec A₀, w.HasCenter R) ∧ S.affineRing = A₀.map ι ∧

        S.localRing = w.R.map ι ∧

        (∀ a ∈ A₀, ‖S.residueEval (ι a)‖ = w.v a) ∧

        (∀ j, b j ∈ A₀ ∧ (∀ R ∈ Desingularization.LogRegularModels.spec A₀, b j ∈ β R) ∧ Ch.idealGenerators j = ι (b j)) ∧
        (∀ f ∈ A₀, (∀ R ∈ Desingularization.LogRegularModels.spec A₀, f ∈ β R) →
          ∃ a : Fin Ch.numIdealGenerators → K, (∀ j, a j ∈ A₀) ∧ f = ∑ j, a j * b j) ∧

        fπ ∈ A₀ ∧ fπ ≠ 0 ∧ Ch.boundaryEquation = ι fπ ∧
        (∀ R ∈ Desingularization.LogRegularModels.spec A₀, Desingularization.LogRegularModels.pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) R = Desingularization.LogRegularModels.spanIn R {fπ}) ∧

        (∀ R ∈ Desingularization.LogRegularModels.spec A₀, ∀ R₀ ∈ spaceOfAffineCharts AX, Desingularization.LogRegularModels.Dominates R R₀ → IsLocalGeneratorAt k D R₀ l) ∧
        (∀ a : K, S.foliationDerivation (ι a) = ι (l * D a)) ∧

        (S.ParamResiduesZeroAndResidueDerivationNeZero → ∀ Q : ℝ → Local.ThickTowers.RequirementRules S.extendedTower, (∀ γ, (Q γ).IsAdmissible S.frame) → Local.BoundedCase.GammaOnlyAtLevelZero Q →
          ∃ c : Local.Derivations.TowerChart S.frame S.extendedTower, c.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ Local.Derivations.divisibleValueGroup S.residueField ∧ γ ∈ c.lattice ∧ (Q γ).Meets c ∧
            c.IsMonomialTimesUnit S.extendedTower.numBlocks (Local.Derivations.addValReal (Local.BoundedCase.maxFrameCoeff S.frame S.residueDerivation)) (Local.BoundedCase.maxFrameCoeff S.frame S.residueDerivation) ∧
            ∃ θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks),
              (∀ h : S.extendedTower.stageField S.frame S.extendedTower.numBlocks,
                (θ h : Ω) = S.frame.valuePow (-γ) * Local.Derivations.derivationToFun S.residueDerivation (h : Ω) / Local.BoundedCase.maxFrameCoeff S.frame S.residueDerivation) ∧
              Local.ThickTowers.IsGoodLogDerivation c θ)

end Foliation.Curves.LocalToGlobal
