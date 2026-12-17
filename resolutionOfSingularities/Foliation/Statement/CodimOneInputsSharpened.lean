import Foliation.Statement.CodimOneInputsLocalStep
import Foliation.Curves.Local.ThickTowers.GoodRescalingWithSplitting

universe u

namespace Foliation.Statement

section C4R0e

open Curves.Local.Derivations Curves.Local.BoundedCase
open Curves.Local.ThickTowers
open Curves.Local.NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def BoundedCaseChartExistsWithin {K : IntermediateField k Ω} {F : MonomialFrame K} {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}
    (U : BoundedCaseChoices K F D) (e : ℝ) : Prop :=
  ∀ Q : ℝ → RequirementRules (U.adaptedTower.tower.snoc U.denseBlock), (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
    ∃ c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock), c.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup K ∧ γ ∈ c.lattice ∧
      U.adaptedTower.φ ≤ γ ∧ γ < U.adaptedTower.φ + e ∧ (Q γ).Meets c ∧
      ∃ Dsh : Derivation k (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks),
        derivationOrderOn (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (fun h => (Dsh h : Ω)) = ((U.adaptedTower.φ : ℝ) : EReal) ∧
        (KillsBaseField F D → ∀ a : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (a : Ω) ∈ frameFieldAlgClosure F → Dsh a = 0) ∧
        ∃ V : Derivation k (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks),
          (∀ h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (V h : Ω) = F.valuePow (-γ) * (Dsh h : Ω)) ∧
          IsGoodLogDerivation c.restrict V ∧ derivationExtendKillingAdjoined c V ∈ c.logDerivations ∧
          (γ = U.adaptedTower.φ ∨ ∃ s : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (s : Ω) ∈ c.restrict.stageRing U.adaptedTower.tower.numBlocks ∧ ¬ ‖(V s : Ω)‖ < 1) ∧
          ∃ (m : ℕ) (g : Fin m → (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
            (W : Fin m → Derivation k ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
              ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)),
            (∀ i, W i ∈ c.logDerivations ∧ ∃ N ∈ c.lattice, (g i : Ω) = F.valuePow N ∧
              (g i : Ω) ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)) ∧
            (derivationExtendKillingAdjoined c V + ∑ i, g i • W i) ∈ c.logDerivations ∧
            ∀ h : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks,
              ((derivationExtendKillingAdjoined c V + ∑ i, g i • W i) h : Ω) = F.valuePow (-γ) * derivationToFun D (h : Ω)

theorem boundedCaseChartExistsWithin_one_iff {K : IntermediateField k Ω} {F : MonomialFrame K} {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}
    (U : BoundedCaseChoices K F D) : BoundedCaseChartExistsWithin U 1 ↔ BoundedCaseChartExists U := Iff.rfl

def BoundedCaseChartExistsArbitrarilyClose (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (U : BoundedCaseChoices K F D), U.IsGoodSetup →
    U.adaptedTower.φ < U.patternStep → (U.patternStep : EReal) ≤ phiBaseField F D → ∀ e : ℝ, 0 < e → BoundedCaseChartExistsWithin U e

end C4R0e

section C2x4

open scoped NNReal
open Curves.Local.Derivations Curves.Local.ThickTowers Finset

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

def StrongGoodChartFor {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D)
    (Dsh : Derivation k A.topField A.topField) (e₀ : ℝ) (Q : ℝ → RequirementRules A.tower) (R : TowerChart F A.tower) (γ : ℝ) : Prop :=
  IsGoodRescaling A Dsh e₀ Q R γ ∧
  ∃ (R0 : TowerChart F A.tower) (η₀ : ℝ) (Dlow Dp : Derivation k Ω Ω) (g : Ω),

    0 < adaptedMinMu A ∧ 0 < adaptedMinEps A ∧ adaptedMinMu A ≤ A.τ / 4 ∧
    R0.IsTowerChart ∧ R0.totalGap = (η₀ : EReal) ∧ 0 ≤ η₀ ∧ η₀ < Min.min (adaptedMinEps A) (adaptedMinMu A / 10) ∧ η₀ < A.τ / 4 ∧
    R0.lattice ≤ R.lattice ∧ R0.residueField ≤ R.residueField ∧ (∀ p, R0.normalizedCoord p ∈ R.stageRing A.tower.numBlocks) ∧

    Dp = A.splitByChart R0 (extendTopDerivation A Dsh) ∧
    (A.tieLength = 0 → g = 1 ∧ Dlow = lowPartNoTie R0 A.residueX A.residueT (extendTopDerivation A Dsh)) ∧
    (0 < A.tieLength → g = splitFactorTie R0 A.tieLength (singletonBlockElem A.tower (A.tieLength - 1)) (extendTopDerivation A Dsh) ∧
      Dlow = lowPartTie R0 A.tieLength (extendTopDerivation A Dsh)) ∧
    (∀ a ∈ A.topField, Dlow a ∈ A.topField) ∧ (∀ a ∈ A.topField, Dp a ∈ A.topField) ∧ g ∈ A.topField ∧
    (∀ h : A.topField, (Dsh h : Ω) = Dlow h + g * Dp h) ∧
    g ≠ 0 ∧ R.IsMonomialTimesUnit A.tower.numBlocks (addValReal g) g ∧ addVal g = ((A.φ - A.φ' : ℝ) : EReal) ∧
    (∃ γ' : ℝ, γ' ∈ R.lattice ∧ F.valuePow γ' ∈ normLtOneInSubalgebra (R.stageRing 0) ∧ ∃ W ∈ R.logDerivations,
      ∀ h : A.topField, F.valuePow (-γ) * Dlow h = F.valuePow γ' * ((W h : A.topField) : Ω)) ∧

    Dp ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧ (∀ a ∈ A.tieField, Dp a ∈ A.tieField) ∧ derivationOrder Dp = (A.φ' : EReal) ∧
    Dp - A.splitDerivation ∈ boundedDerivationsKilling A.tieField ∧ ((A.φ' + A.τ / 2 : ℝ) : EReal) ≤ derivationOrder (Dp - A.splitDerivation) ∧
    (0 < A.tieLength → (∀ a ∈ A.tower.stageField F (A.tieLength - 1), Dp a = 0) ∧ Dp (singletonBlockElem A.tower (A.tieLength - 1)) = 1) ∧
    (A.tieLength = 0 → (∀ l, Dp (F.valueCoord l) = A.residueX l * F.valueCoord l) ∧ ∀ j, Dp (F.residueCoord j) = A.residueT j) ∧
    A.TowerIndexedLieEstimate Dp (fun _ => adaptedMinMu A) (fun _ => adaptedMinEps A) ∧

    (∃ κ G Er : A.tower.Index → Ω, ∀ p : A.tower.Index, A.tieLength ≤ p.1.val →
      (Dp (F.valuePow (R.radius p)) = κ p * F.valuePow (R.radius p) ∧ (0 < A.tieLength → κ p = 0) ∧
        (A.tieLength = 0 → κ p ∈ residueCoordAlgClosure F)) ∧
      Dp (R.normalizedCoord p) = G p + companionPartOf F.valuePow A.φ' (fun s => A.blockConst ⟨p.1, s⟩) (fun s => R.radius ⟨p.1, s⟩)
          (fun s => R.normalizedCoord ⟨p.1, s⟩) p.2 - κ p * R.normalizedCoord p + Er p ∧
      G p = (chartBlockData A R0 R Dp κ p.1).constantPart F.valuePow p.2 ∧
      G p ∈ A.tower.stageField F p.1 ∧
      (G p = 0 ∨ (R.IsMonomialTimesUnit p.1.val (addValReal (G p)) (G p) ∧ A.φ' < addValReal (G p) ∧
        F.valuePow (addValReal (G p) - (γ - addValReal g)) ∈ normLtOneInSubalgebra (R.stageRing 0))) ∧
      Er p ∈ AddSubmonoid.closure {z | ∃ N ∈ R.lattice, A.φ' + adaptedMinMu A / 2 < N ∧
        F.valuePow (N - (γ - addValReal g)) ∈ normLtOneInSubalgebra (R.stageRing 0) ∧ ∃ r ∈ R.stageRing A.tower.numBlocks, z = F.valuePow N * r} ∧
      ∃ m ∈ normLtOneInSubalgebra (R.stageRing A.tower.numBlocks), Er p = F.valuePow (γ - addValReal g) * m) ∧

    ((A.tieLength = 0 ∨ ∃ p : A.tower.Index, A.tieLength ≤ p.1.val ∧ A.blockConst p ≠ 0) →
      ∀ b : Fin A.tower.numBlocks, A.tieLength ≤ b.val → ∀ t t' : Fin (A.tower.blockLen b),
        R.radius ⟨b, t'⟩ - (t'.val : ℝ) * A.φ' = R.radius ⟨b, t⟩ - (t.val : ℝ) * A.φ') ∧

    (0 < A.tieLength → (γ = A.φ ↔ ∃ p : A.tower.Index, A.tieLength ≤ p.1.val ∧ A.blockConst p ≠ 0)) ∧
    (0 < A.tieLength → (∃ p : A.tower.Index, A.tieLength ≤ p.1.val ∧ A.blockConst p ≠ 0) →
      A.φ' ∈ R.lattice ∧ ∃ θ : Derivation k A.topField A.topField,
        (∀ h : A.topField, (θ h : Ω) = F.valuePow (-A.φ') * Dp h) ∧ θ ∈ R.logDerivations ∧
        (∀ s : A.topField, (s : Ω) ∈ R.stageRing A.tower.numBlocks → ((θ s : A.topField) : Ω) ∈ normLtOneInSubalgebra (R.stageRing A.tower.numBlocks)) ∧
        (∀ n : ℕ, ∃ s : A.topField, (s : Ω) ∈ normLtOneInSubalgebra (R.stageRing A.tower.numBlocks) ∧
          (((⇑θ)^[n] s : A.topField) : Ω) ∉ idealSpanNormLtOneSq (R.stageRing A.tower.numBlocks)) ∧
        ∃ e : Ω, e = F.valuePow (-addValReal g) * g ∧ e ≠ 0 ∧ e ∈ R.stageRing A.tower.numBlocks ∧ e⁻¹ ∈ R.stageRing A.tower.numBlocks ∧
          ∃ γ' : ℝ, γ' ∈ R.lattice ∧ F.valuePow γ' ∈ normLtOneInSubalgebra (R.stageRing 0) ∧ ∃ W ∈ R.logDerivations, ∀ h : A.topField,
            F.valuePow (-γ) * (Dsh h : Ω) = e * ((θ h : A.topField) : Ω) + F.valuePow γ' * ((W h : A.topField) : Ω)) ∧
    (0 < A.tieLength → (∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p = 0) →

      (∀ b : Fin A.tower.numBlocks, A.tieLength ≤ b.val → ∀ t t' : Fin (A.tower.blockLen b), t'.val = t.val + 1 →
        (A.tower.breadthAt F ⟨b, t'⟩).toReal - R.radius ⟨b, t'⟩ < (A.tower.breadthAt F ⟨b, t⟩).toReal - R.radius ⟨b, t⟩ ∧
        F.valuePow (R.radius ⟨b, t'⟩ - R.radius ⟨b, t⟩ - (γ - addValReal g)) ∈ normLtOneInSubalgebra (R.stageRing 0)) ∧
      ∃ pw : A.tower.Index, pw.1.val + 1 = A.tieLength ∧ ∃ θ : Derivation k A.topField A.topField,
        (∀ h : A.topField, (θ h : Ω) = F.valuePow (R.radius pw) * Dp h) ∧ θ ∈ R.logDerivations ∧
        ∃ s : A.topField, (s : Ω) = R.normalizedCoord pw ∧ ((θ s : A.topField) : Ω) = 1 ∧
          F.valuePow (-γ) * (Dsh s : Ω) ≠ 0 ∧ F.valuePow (-γ) * (Dsh s : Ω) ∈ R.stageRing A.tower.numBlocks ∧
          (F.valuePow (-γ) * (Dsh s : Ω))⁻¹ ∈ R.stageRing A.tower.numBlocks)

theorem thickTowerConclusion_iff_exists_chartSplitting {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D)
    (Dsh : Derivation k A.topField A.topField) (e₀ : ℝ) (Q : ℝ → RequirementRules A.tower) :
    ExistsGoodRescalingWithSplitting A Dsh e₀ Q ↔ ∃ (R : TowerChart F A.tower) (γ : ℝ), StrongGoodChartFor A Dsh e₀ Q R γ := Iff.rfl

def StrongGoodChartExistsSmallEta (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (D : Derivation k Ω Ω) (A : AdaptedTowerData F D), IsAdaptedTower A →
  ∀ Dsh : Derivation k A.topField A.topField,
    ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => D h - (Dsh h : Ω)) →
  ∀ e₀ : ℝ, 0 < e₀ → ∀ η₁ : ℝ, 0 < η₁ →
  ∀ Q : ℝ → RequirementRules A.tower, (∀ γ, (Q γ).IsAdmissible F) →
    (∀ γ γ' j, 1 ≤ j → (Q γ).required j = (Q γ').required j ∧ (Q γ).latticeExponents j = (Q γ').latticeExponents j ∧
      (Q γ).maxIdealExponents j = (Q γ').maxIdealExponents j ∧ (Q γ).residueConstants j = (Q γ').residueConstants j) →
  ∃ (R : TowerChart F A.tower) (γ : ℝ), StrongGoodChartFor A Dsh e₀ Q R γ ∧ R.totalGap < ((η₁ : ℝ) : EReal)

theorem StrongGoodChartExistsSmallEta.thickTowerStrongStatement (F : MonomialFrame K) (h : StrongGoodChartExistsSmallEta K F) : TowerGoodRescalingWithSplitting K F := by
  intro hStd D A hAd Dsh hDsh e₀ he₀ Q hQ hind
  obtain ⟨R, γ, hb, -⟩ := h hStd D A hAd Dsh hDsh e₀ he₀ 1 one_pos Q hQ hind
  exact (thickTowerConclusion_iff_exists_chartSplitting A Dsh e₀ Q).2 ⟨R, γ, hb⟩

end C2x4

end Foliation.Statement
