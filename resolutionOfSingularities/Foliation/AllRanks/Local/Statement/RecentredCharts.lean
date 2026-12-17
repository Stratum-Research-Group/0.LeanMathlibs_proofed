import Foliation.AllRanks.Local.Statement.ValuativeDerivations
namespace Foliation.AllRanks.Local.Statement end Foliation.AllRanks.Local.Statement

universe u

namespace Foliation.AllRanks.Local.GoodLocus

section Recentre
open Curves.Local.Derivations Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable def _root_.Foliation.AllRanks.Local.Statement.recentreAll {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω} (c : TowerChart F T)
    (a₁ : T.Index → Ω) : TowerChart F T :=
  { c with center := a₁ }

def _root_.Foliation.AllRanks.Local.Statement.RecentringPreservesRules (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ T : BlockTower Ω, T.IsBlockTower F → ∀ a₁ : T.Index → (T.Index → Ω × ℝ) → Ω,
    (∀ p, DependsOnlyAbove p.1.val (a₁ p)) →
    (∀ p d, (d p).1 ∈ T.stageField F p.1.val → (((d p).2 : ℝ) : EReal) < addVal (T.elemAt p - (d p).1) →
      a₁ p d ∈ T.stageField F p.1.val ∧ (((d p).2 : ℝ) : EReal) < addVal (T.elemAt p - a₁ p d)) →
    ∀ Q : ℝ → RequirementRules T, (∀ γ, (Q γ).IsAdmissible F) →
      (∀ γ γ' j, 1 ≤ j → (Q γ).required j = (Q γ').required j ∧ (Q γ).latticeExponents j = (Q γ').latticeExponents j ∧
        (Q γ).maxIdealExponents j = (Q γ').maxIdealExponents j ∧ (Q γ).residueConstants j = (Q γ').residueConstants j) →
    ∃ Q' : ℝ → RequirementRules T, (∀ γ, (Q' γ).IsAdmissible F) ∧
      (∀ γ γ' j, 1 ≤ j → (Q' γ).required j = (Q' γ').required j ∧ (Q' γ).latticeExponents j = (Q' γ').latticeExponents j ∧
        (Q' γ).maxIdealExponents j = (Q' γ').maxIdealExponents j ∧ (Q' γ).residueConstants j = (Q' γ').residueConstants j) ∧
      ∀ (γ : ℝ) (c : TowerChart F T), c.IsTowerChart → (Q' γ).Meets c →
        (Statement.recentreAll c (fun p => a₁ p c.dataPairs)).IsTowerChart ∧ (Q γ).Meets (Statement.recentreAll c (fun p => a₁ p c.dataPairs)) ∧
        (∀ j, (Statement.recentreAll c (fun p => a₁ p c.dataPairs)).stageRing j = c.stageRing j) ∧
        (Statement.recentreAll c (fun p => a₁ p c.dataPairs)).logDerivations = c.logDerivations ∧ (Statement.recentreAll c (fun p => a₁ p c.dataPairs)).totalGap = c.totalGap ∧
        ∀ V ∈ c.logDerivations, ∀ (p : T.Index) (s s' : T.stageField F T.numBlocks), (s : Ω) = c.normalizedCoord p →
          (s' : Ω) = (Statement.recentreAll c (fun p => a₁ p c.dataPairs)).normalizedCoord p →
          ((V s' : T.stageField F T.numBlocks) : Ω) - ((V s : T.stageField F T.numBlocks) : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)

end Recentre

end Foliation.AllRanks.Local.GoodLocus
