import Foliation.Curves.LocalToGlobal.SettingFromModelStatement

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

namespace StrictHenselianSetting

variable (S : StrictHenselianSetting k Ω E)

def HasProvidedTower : Prop :=
  S.ParamResiduesZeroAndResidueDerivationNeZero → ∀ Q : ℝ → RequirementRules S.extendedTower, (∀ γ, (Q γ).IsAdmissible S.frame) → GammaOnlyAtLevelZero Q →
    ∃ c : TowerChart S.frame S.extendedTower, c.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup S.residueField ∧ γ ∈ c.lattice ∧ (Q γ).Meets c ∧
      c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (maxFrameCoeff S.frame S.residueDerivation)) (maxFrameCoeff S.frame S.residueDerivation) ∧
      ∃ θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks),
        (∀ h : S.extendedTower.stageField S.frame S.extendedTower.numBlocks,
          (θ h : Ω) = S.frame.valuePow (-γ) * derivationToFun S.residueDerivation (h : Ω) / maxFrameCoeff S.frame S.residueDerivation) ∧
        IsGoodLogDerivation c θ

noncomputable def rootsSubfield (c : TowerChart S.frame S.extendedTower) (Mv : Fin S.dim → ℝ) : IntermediateField S.functionField E :=
  IntermediateField.adjoin S.functionField (Set.range (S.rootsAtCenter c Mv) ∪ {ζ | ζ ^ S.kummerDegree c = 1})

noncomputable def rootsSubfieldRing (c : TowerChart S.frame S.extendedTower) (Mv : Fin S.dim → ℝ) : Subalgebra k E :=
  S.chartInterKummer c Mv ⊓ ((S.rootsSubfield c Mv).restrictScalars k).toSubalgebra

def integralClosureInRootsSubfield (c : TowerChart S.frame S.extendedTower) (Mv : Fin S.dim → ℝ) : Set E :=
  {x | x ∈ S.rootsSubfield c Mv ∧ ∃ p : Polynomial E, p.Monic ∧ (∀ j, p.coeff j ∈ S.chartInterKummer c Mv ∧ p.coeff j ∈ S.functionField) ∧
    p.eval x = 0}

end StrictHenselianSetting

def ChartsExist (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) : Prop :=
  ∃ (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (s0 M γT : ℝ), S.IsCentreBoundAdmissible Cq ∧ S.IsScaleChoice Ch Cq c s0 M γT ∧
    S.ChartMeetsRequirements Ch Cq c s0 M γT ∧ (S.ParamResiduesZeroAndResidueDerivationNeZero → S.HasGoodResidueDerivation c γT) ∧ ∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField

def ChartsExistClaim : Prop :=
  ∀ (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
    (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S), S.IsStandard → Ch.IsValid → S.HasProvidedTower → ChartsExist S Ch

def IntersectionIsLocalizationOfNormalization (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) : Prop :=
  ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq → ∀ (c : TowerChart S.frame S.extendedTower) (s0 M γT : ℝ),
    S.IsScaleChoice Ch Cq c s0 M γT → S.ChartMeetsRequirements Ch Cq c s0 M γT → (S.ParamResiduesZeroAndResidueDerivationNeZero → S.HasGoodResidueDerivation c γT) →
    (∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField) →
    (S.rootsSubfieldRing c (S.scaleExponent s0 M) : Set E) =
      {z | ∃ a ∈ S.integralClosureInRootsSubfield c (S.scaleExponent s0 M), ∃ b ∈ S.integralClosureInRootsSubfield c (S.scaleExponent s0 M),
        ¬ Statement.CompleteModels.IsNonunitIn (S.rootsSubfieldRing c (S.scaleExponent s0 M) : Set E) b ∧ z = a / b}

end Foliation.Curves.LocalToGlobal
