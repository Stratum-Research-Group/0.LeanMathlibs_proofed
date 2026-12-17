import Foliation.Curves.Local.ThickTowers.GoodRescalingWithSplitting
import Foliation.AllRanks.Local.DenseTowers.GoodChartReduction
import Foliation.AllRanks.Local.DenseTowers.StarFormulaCharts
import Foliation.Curves.Local.ThickTowers.RescaledDerivative

open scoped NNReal
open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.AllRanks.Local.DenseTowers

open Curves.Local.ThickTowers
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

def GoodChartFor {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D)
    (Dsh : Derivation k A.topField A.topField) (e₀ : ℝ) (Q : ℝ → RequirementRules A.tower) (R : TowerChart F A.tower) (γ : ℝ) : Prop :=
  R.IsTowerChart ∧ γ ∈ divisibleValueGroup K ∧ γ ∈ R.lattice ∧ A.φ ≤ γ ∧ γ < A.φ + e₀ ∧
    (Q γ).Meets R ∧
    (∃ V : Derivation k A.topField A.topField, (∀ h : A.topField, (V h : Ω) = F.valuePow (-γ) * (Dsh h : Ω)) ∧
      IsGoodLogDerivation R V) ∧
    (A.tieLength = 0 → γ = 0 ∧
      ((∃ (l : Fin F.valueRank) (s : A.topField), (s : Ω) = R.monomial l ∧ (Dsh s : Ω) ≠ 0 ∧
          (Dsh s : Ω) / s ≠ 0 ∧ (Dsh s : Ω) / s ∈ R.stageRing A.tower.numBlocks ∧ ((Dsh s : Ω) / s)⁻¹ ∈ R.stageRing A.tower.numBlocks) ∨
       (∃ (j : Fin F.residueTrdeg) (s : A.topField), (s : Ω) = F.residueCoord j ∧ (Dsh s : Ω) ≠ 0 ∧
          (Dsh s : Ω) ≠ 0 ∧ (Dsh s : Ω) ∈ R.stageRing A.tower.numBlocks ∧ ((Dsh s : Ω))⁻¹ ∈ R.stageRing A.tower.numBlocks))) ∧
    (0 < A.tieLength → γ = A.φ ∨
      (A.φ < γ ∧
        (∀ (hw : A.tieLength - 1 < A.tower.numBlocks) (t : Fin (A.tower.blockLen ⟨A.tieLength - 1, hw⟩)),
          (γ : EReal) = (A.φ : EReal) + (A.tower.breadthAt F ⟨⟨A.tieLength - 1, hw⟩, t⟩ - ((R.radius ⟨⟨A.tieLength - 1, hw⟩, t⟩ : ℝ) : EReal))) ∧
        ∃ s : A.topField, (s : Ω) ∈ R.stageRing A.tower.numBlocks ∧ ¬ ‖F.valuePow (-γ) * (Dsh s : Ω)‖ < 1))

theorem goodChartConclusion_of_goodChartFor {F : MonomialFrame K} {D : Derivation k Ω Ω} {A : AdaptedTowerData F D}
    {Dsh : Derivation k A.topField A.topField} {e₀ : ℝ} {Q : ℝ → RequirementRules A.tower} {R : TowerChart F A.tower} {γ : ℝ}
    (h : GoodChartFor A Dsh e₀ Q R γ) : GoodChartConclusion A Dsh e₀ Q :=
  ⟨R, h.1, γ, h.2⟩

def StrongGoodChartConclusion {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D)
    (Dsh : Derivation k A.topField A.topField) (e₀ : ℝ) (Q : ℝ → RequirementRules A.tower) : Prop :=
  ∃ (R : TowerChart F A.tower) (γ : ℝ), GoodChartFor A Dsh e₀ Q R γ ∧
  ∃ (R0 : TowerChart F A.tower) (η₀ : ℝ) (Dlow Dp : Derivation k Ω Ω) (g : Ω),

    0 < uniformMu A ∧ 0 < uniformEps A ∧ uniformMu A ≤ A.τ / 4 ∧
    R0.IsTowerChart ∧ R0.totalGap = (η₀ : EReal) ∧ 0 ≤ η₀ ∧ η₀ < Min.min (uniformEps A) (uniformMu A / 10) ∧ η₀ < A.τ / 4 ∧
    R0.lattice ≤ R.lattice ∧ R0.residueField ≤ R.residueField ∧ (∀ p, R0.normalizedCoord p ∈ R.stageRing A.tower.numBlocks) ∧

    Dp = A.splitByChart R0 (boundedExtension A Dsh) ∧
    (A.tieLength = 0 → g = 1 ∧ Dlow = lowPartNoTie R0 A.xResidue A.tResidue (boundedExtension A Dsh)) ∧
    (0 < A.tieLength → g = splitFactorTie R0 A.tieLength (singletonBlockElem A.tower (A.tieLength - 1)) (boundedExtension A Dsh) ∧
      Dlow = lowPartTie R0 A.tieLength (boundedExtension A Dsh)) ∧
    (∀ a ∈ A.topField, Dlow a ∈ A.topField) ∧ (∀ a ∈ A.topField, Dp a ∈ A.topField) ∧ g ∈ A.topField ∧
    (∀ h : A.topField, (Dsh h : Ω) = Dlow h + g * Dp h) ∧
    g ≠ 0 ∧ R.IsMonomialTimesUnit A.tower.numBlocks (addValReal g) g ∧ addVal g = ((A.φ - A.φ' : ℝ) : EReal) ∧
    (∃ γ' : ℝ, γ' ∈ R.lattice ∧ F.valuePow γ' ∈ normLtOneInSubalgebra (R.stageRing 0) ∧ ∃ W ∈ R.logDerivations,
      ∀ h : A.topField, F.valuePow (-γ) * Dlow h = F.valuePow γ' * ((W h : A.topField) : Ω)) ∧

    Dp ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧ (∀ a ∈ A.tieField, Dp a ∈ A.tieField) ∧ derivationOrder Dp = (A.φ' : EReal) ∧
    Dp - A.fixedSplitting ∈ boundedDerivationsKilling A.tieField ∧ ((A.φ' + A.τ / 2 : ℝ) : EReal) ≤ derivationOrder (Dp - A.fixedSplitting) ∧
    (0 < A.tieLength → (∀ a ∈ A.tower.stageField F (A.tieLength - 1), Dp a = 0) ∧ Dp (singletonBlockElem A.tower (A.tieLength - 1)) = 1) ∧
    (A.tieLength = 0 → (∀ l, Dp (F.valueCoord l) = A.xResidue l * F.valueCoord l) ∧ ∀ j, Dp (F.residueCoord j) = A.tResidue j) ∧
    A.LieDerivativeBoundsFor Dp (fun _ => uniformMu A) (fun _ => uniformEps A) ∧

    (∃ κ G Er : A.tower.Index → Ω, ∀ p : A.tower.Index, A.tieLength ≤ p.1.val →
      (Dp (F.valuePow (R.radius p)) = κ p * F.valuePow (R.radius p) ∧ (0 < A.tieLength → κ p = 0) ∧
        (A.tieLength = 0 → κ p ∈ residueCoordAlgClosure F)) ∧
      Dp (R.normalizedCoord p) = G p + companionPartOf F.valuePow A.φ' (fun s => A.blockConst ⟨p.1, s⟩) (fun s => R.radius ⟨p.1, s⟩)
          (fun s => R.normalizedCoord ⟨p.1, s⟩) p.2 - κ p * R.normalizedCoord p + Er p ∧
      G p = (starBlockData A R0 R Dp κ p.1).constantPart F.valuePow p.2 ∧
      G p ∈ A.tower.stageField F p.1 ∧
      (G p = 0 ∨ (R.IsMonomialTimesUnit p.1.val (addValReal (G p)) (G p) ∧ A.φ' < addValReal (G p) ∧
        F.valuePow (addValReal (G p) - (γ - addValReal g)) ∈ normLtOneInSubalgebra (R.stageRing 0))) ∧
      Er p ∈ AddSubmonoid.closure {z | ∃ N ∈ R.lattice, A.φ' + uniformMu A / 2 < N ∧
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

def StrongGoodChartExists (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (D : Derivation k Ω Ω) (A : AdaptedTowerData F D), IsAdapted A →
  ∀ Dsh : Derivation k A.topField A.topField,
    ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => D h - (Dsh h : Ω)) →
  ∀ e₀ : ℝ, 0 < e₀ →
  ∀ Q : ℝ → RequirementRules A.tower, (∀ γ, (Q γ).IsAdmissible F) →
    (∀ γ γ' j, 1 ≤ j → (Q γ).required j = (Q γ').required j ∧ (Q γ).latticeExponents j = (Q γ').latticeExponents j ∧
      (Q γ).maxIdealExponents j = (Q γ').maxIdealExponents j ∧ (Q γ).residueConstants j = (Q γ').residueConstants j) →
  StrongGoodChartConclusion A Dsh e₀ Q

theorem goodChartConclusion_of_strong {F : MonomialFrame K} {D : Derivation k Ω Ω} {A : AdaptedTowerData F D}
    {Dsh : Derivation k A.topField A.topField} {e₀ : ℝ} {Q : ℝ → RequirementRules A.tower}
    (h : StrongGoodChartConclusion A Dsh e₀ Q) : GoodChartConclusion A Dsh e₀ Q := by
  obtain ⟨R, γ, hb, -⟩ := h
  exact goodChartConclusion_of_goodChartFor hb

theorem goodChartExists_of_strong (F : MonomialFrame K) (h : StrongGoodChartExists K F) : GoodChartExists K F :=
  goodChartExists_of_conclusion F fun hStd D A hAd Dsh hDsh e₀ he₀ Q hQ hind =>
    goodChartConclusion_of_strong (h hStd D A hAd Dsh hDsh e₀ he₀ Q hQ hind)

end Foliation.AllRanks.Local.DenseTowers
