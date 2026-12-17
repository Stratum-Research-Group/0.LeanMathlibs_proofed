import Foliation.Curves.LocalToGlobal.HenselChartStatements

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable (S : StrictHenselianSetting k Ω E)

noncomputable def veryGoodSubfield (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : IntermediateField S.functionField E :=
  IntermediateField.adjoin S.functionField (Set.range (S.rootsAtCenter c M) ∪ {ζ | ζ ^ S.kummerDegree c = 1})

noncomputable def veryGoodRing (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Subalgebra k E :=
  S.chartInterKummer c M ⊓ ((S.veryGoodSubfield c M).restrictScalars k).toSubalgebra

noncomputable def centreLocalRing (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Subalgebra k E :=
  S.chartInterKummer c M ⊓ S.functionField.toSubalgebra

end StrictHenselianSetting

def VeryGoodCentreInput (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) : Prop :=
  ∀ (Cq : Ω → ℝ), S.IsCentreBoundAdmissible Cq → ∀ (c : TowerChart S.frame S.extendedTower) (s0 M γT : ℝ),
    S.IsScaleChoice Ch Cq c s0 M γT → S.ChartMeetsRequirements Ch Cq c s0 M γT → (S.ParamResiduesZeroAndResidueDerivationNeZero → S.HasGoodResidueDerivation c γT) →
    (∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField) →
    IsRegularLocalRing (S.veryGoodRing c (S.scaleExponent s0 M)) ∧
      Statement.CompleteModels.IsLogCanonicalAt k (S.veryGoodRing c (S.scaleExponent s0 M)) (fun x => (S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M))⁻¹ * S.foliationDerivation x)

def VeryGoodCentreInputOfNoetherian (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) : Prop :=
  ∀ (Cq : Ω → ℝ), S.IsCentreBoundAdmissible Cq → ∀ (c : TowerChart S.frame S.extendedTower) (s0 M γT : ℝ),
    S.IsScaleChoice Ch Cq c s0 M γT → S.ChartMeetsRequirements Ch Cq c s0 M γT → (S.ParamResiduesZeroAndResidueDerivationNeZero → S.HasGoodResidueDerivation c γT) →
    (∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField) →
    IsNoetherianRing (S.centreLocalRing c (S.scaleExponent s0 M)) →
    (∀ z ∈ S.chartInterKummer c (S.scaleExponent s0 M), ∃ a b : E, a ∈ S.kummerExtension c ∧ IsIntegral (S.centreLocalRing c (S.scaleExponent s0 M)) a ∧
      b ∈ S.kummerExtension c ∧ IsIntegral (S.centreLocalRing c (S.scaleExponent s0 M)) b ∧ b ≠ 0 ∧ b⁻¹ ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∧ z = a / b) →
    IsRegularLocalRing (S.veryGoodRing c (S.scaleExponent s0 M)) ∧
      Statement.CompleteModels.IsLogCanonicalAt k (S.veryGoodRing c (S.scaleExponent s0 M)) (fun x => (S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M))⁻¹ * S.foliationDerivation x)

end Foliation.Curves.LocalToGlobal
