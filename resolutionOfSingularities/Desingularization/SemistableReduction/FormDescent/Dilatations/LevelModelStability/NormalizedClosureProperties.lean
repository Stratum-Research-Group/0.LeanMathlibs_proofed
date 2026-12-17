import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrames
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

def NormalizedClosureProperties {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] : Prop :=
  ∀ (X : ModelSpace vk K) (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K'), IsSeparatedVariety X → ξ ∈ X → IsResidueMap ξ ρ →
  IsSeparatedVariety (restrictedSpace X ρ) ∧
  (∀ R' R₁ R₂, IsLocalSubalgebra R' → LiesOver X ρ R' R₁ → LiesOver X ρ R' R₂ → R₁ = R₂) ∧
  (∀ R ∈ X, R ≤ ξ → IsLocalSubalgebra (residueImage ρ R) ∧ IsEssentiallyFiniteType (residueImage ρ R) ∧ (∃ R' ∈ restrictedSpace X ρ, LiesOver X ρ R' R) ∧
    (IsNormal (residueImage ρ R) → ∀ R', (R' ∈ restrictedSpace X ρ ∧ LiesOver X ρ R' R) ↔ R' = residueImage ρ R) ∧
    ∀ R₁ ∈ X, R ≤ R₁ → R₁ ≤ ξ → residueImage ρ R₁ ∈ spec (residueImage ρ R)) ∧
  (∀ O, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O → spec O ⊆ X → O ≤ ξ → ξ ∈ spec O ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) ∧
    (∀ R', R' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) ↔ R' ∈ restrictedSpace X ρ ∧ ∃ R ∈ spec O, LiesOver X ρ R' R) ∧
    ∀ J S, IsGeneratedOn O J S → IsGeneratedOn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) (restrictIdeal X ρ J) (residueImageSet ρ S)) ∧
  (∀ J R' R, IsLocalSubalgebra R' → LiesOver X ρ R' R → restrictIdeal X ρ J R' = span R' (residueImageSet ρ (J R))) ∧
  ∀ J', IsCoherentIdealSheaf (restrictedSpace X ρ) J' → IsCoherentIdealSheaf X (preimageIdeal X ρ J') ∧ ∀ O, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O → spec O ⊆ X → O ≤ ξ →
    IsGeneratedOn O (preimageIdeal X ρ J') {f | f ∈ O ∧ ∀ h : f ∈ ξ, ρ ⟨f, h⟩ ∈ sections (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) J'}

def NormalizedClosurePropertiesAtLevel {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (L₀ : DiscreteSubfield g) (Ks TargetResidueField : Type u) [Field Ks] [Algebra L₀.E Ks] [Field TargetResidueField] [Algebra L₀.E TargetResidueField],
    Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite L₀.valuation TargetResidueField → NormalizedClosureProperties L₀.valuation Ks TargetResidueField

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
