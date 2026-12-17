import Foliation.Curves.Local.BoundedCase.NormalisationAndCases

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure RestrictsToNonzeroDerivation (K : IntermediateField k Ω) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) : Prop where
  apply_mem : ∀ a : algClosureInCompletion K, (a : Ω) ∈ K → ((D a : algClosureInCompletion K) : Ω) ∈ K
  exists_apply_ne_zero : ∃ a : algClosureInCompletion K, (a : Ω) ∈ K ∧ D a ≠ 0

def IsMaxThickTowerWithDenseBlock (K : IntermediateField k Ω) (F : MonomialFrame K) (T : BlockTower Ω) {n : ℕ} (z : Fin n → Ω)
    (T' : BlockTower Ω) : Prop :=
  T.IsMaximalThick F ∧ (∀ p, T.elemAt p ∈ K) ∧ (∀ l, z l ∈ K) ∧ (n = 0 → T' = T) ∧ (0 < n → T' = T.snoc z) ∧
    T'.IsBlockTower F ∧ T'.stageField F T'.numBlocks = algClosureInCompletion K

def GoodChartExists (K : IntermediateField k Ω) (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) : Prop :=
  ∃ (T : BlockTower Ω) (n : ℕ) (z : Fin n → Ω) (T' : BlockTower Ω), IsMaxThickTowerWithDenseBlock K F T z T' ∧
    ∀ Q : ℝ → RequirementRules T', (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
      ∃ c : TowerChart F T', c.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup K ∧ γ ∈ c.lattice ∧ (Q γ).Meets c ∧
        ∃ θ : Derivation k (T'.stageField F T'.numBlocks) (T'.stageField F T'.numBlocks),
          (∀ h : T'.stageField F T'.numBlocks, (θ h : Ω) = F.valuePow (-γ) * derivationToFun D (h : Ω)) ∧ IsGoodLogDerivation c θ

def GoodChartExistsOfNormalised (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K), RestrictsToNonzeroDerivation K D → IsNormalised F D → GoodChartExists K F D

def ScaledGoodChartExists (K : IntermediateField k Ω) (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) : Prop :=
  ∃ (T : BlockTower Ω) (n : ℕ) (z : Fin n → Ω) (T' : BlockTower Ω), IsMaxThickTowerWithDenseBlock K F T z T' ∧
    ∀ Q : ℝ → RequirementRules T', (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
      ∃ c : TowerChart F T', c.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup K ∧ γ ∈ c.lattice ∧ (Q γ).Meets c ∧
        c.IsMonomialTimesUnit T'.numBlocks (addValReal (maxFrameCoeff F D)) (maxFrameCoeff F D) ∧
        ∃ θ : Derivation k (T'.stageField F T'.numBlocks) (T'.stageField F T'.numBlocks),
          (∀ h : T'.stageField F T'.numBlocks, (θ h : Ω) = F.valuePow (-γ) * derivationToFun D (h : Ω) / maxFrameCoeff F D) ∧ IsGoodLogDerivation c θ

def ScaledGoodChartExistsOfStandard (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K), RestrictsToNonzeroDerivation K D → ScaledGoodChartExists K F D

def ChartMeetingRulesExistsOnDenseBlock (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (T : BlockTower Ω) (n : ℕ) (z : Fin n → Ω), 0 < n → IsMaxThickTowerWithDenseBlock K F T z (T.snoc z) →
    ∀ Q : RequirementRules (T.snoc z), Q.IsAdmissible F → ∃ c : TowerChart F (T.snoc z), c.IsTowerChart ∧ Q.Meets c

def TopRequirementReducesToFiniteSet (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (T : BlockTower Ω) (n : ℕ) (z : Fin n → Ω), 0 < n → IsMaxThickTowerWithDenseBlock K F T z (T.snoc z) →
    ∀ h ∈ normLeOneIn (algClosureInCompletion K), ∃ ρ0 : ℝ, ∀ zd : BlockData Ω n, IsBlockData K (T.stageField F T.numBlocks) z zd → (∀ l, ρ0 < zd.radius l) →
      h ∈ blockHenselization F (T.stageField F T.numBlocks) z zd ∧
      ∃ S : Finset Ω, (↑S : Set Ω) ⊆ normLeOneIn (T.stageField F T.numBlocks) ∧
        ∀ c : TowerChart F (T.snoc z), c.IsTowerChart → c.lastBlockData = zd → (↑S : Set Ω) ⊆ c.stageRing T.numBlocks →
          h ∈ c.stageRing (T.snoc z).numBlocks

end Foliation.Curves.Local.BoundedCase
