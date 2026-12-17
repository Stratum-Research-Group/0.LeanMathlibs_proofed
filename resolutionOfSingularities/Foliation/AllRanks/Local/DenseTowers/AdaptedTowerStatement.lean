import Foliation.Curves.Local.ThickTowers.AdaptedTowerStatements

open scoped NNReal
open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers Finset

universe u

namespace Foliation.AllRanks.Local.DenseTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

structure AdaptedTowerData (F : MonomialFrame K) (D : Derivation k Ω Ω) : Type u where

  φ : ℝ
  derivation_mem_bounded : D ∈ Curves.Local.Derivations.boundedDerivations k Ω
  derivation_ne_zero : D ≠ 0
  hφ : derivationOrder D = (φ : EReal)

  tower : BlockTower Ω
  maxThick : tower.IsMaximalThick F

  tieLength : ℕ
  tieLength_le : tieLength ≤ tower.numBlocks
  tie_blockLength_eq_one : ∀ b : Fin tower.numBlocks, b.val < tieLength → tower.blockLen b = 1

  tie_mem_baseField : ∀ p : tower.Index, p.1.val < tieLength → tower.elemAt p ∈ K
  lt_derivationOrderOn_of_lt_tieLength : ∀ m < tieLength, (φ : EReal) < derivationOrderOn (tower.stageField F m) (fun h => D h)
  derivationOrderOn_tieField_eq : derivationOrderOn (tower.stageField F tieLength) (fun h => D h) = (φ : EReal)

  τ : ℝ
  hτ : 0 < τ
  φ' : ℝ
  xResidue : Fin F.valueRank → Ω
  tResidue : Fin F.residueTrdeg → Ω

  conditions_of_tieLength_eq_zero : tieLength = 0 → φ = 0 ∧ φ' = 0 ∧
    (∀ l, xResidue l ∈ residueCoordAlgClosure F ∧ (τ : EReal) ≤ addVal (D (F.valueCoord l) / F.valueCoord l - xResidue l)) ∧
    (∀ j, tResidue j ∈ residueCoordAlgClosure F ∧ (τ : EReal) ≤ addVal (D (F.residueCoord j) - tResidue j))

  conditions_of_tieLength_pos : 0 < tieLength → (derivationOrderOn (tower.stageField F (tieLength - 1)) (fun h => D h) ≠ ⊤ →
      ((φ + τ : ℝ) : EReal) = derivationOrderOn (tower.stageField F (tieLength - 1)) (fun h => D h)) ∧
    breadth (tower.stageField F (tieLength - 1)) (singletonBlockElem tower (tieLength - 1)) = ((-φ' : ℝ) : EReal)

  chartTower : BlockTower Ω
  chartTower_maxThick : chartTower.IsMaximalThick F
  tieLength_le_chartTower : tieLength ≤ chartTower.numBlocks
  chartTower_tie_eq : ∀ b : Fin chartTower.numBlocks, b.val < tieLength → chartTower.blockLen b = 1 ∧ singletonBlockElem chartTower b = singletonBlockElem tower b
  natChart : TowerChart F chartTower
  natChart_isChart : natChart.IsTowerChart
  natChart_eta_lt : natChart.totalGap < ((τ / 4 : ℝ) : EReal)

  β : Fin tower.numBlocks → ℝ
  blockConst : tower.Index → Ω
  μ : Fin tower.numBlocks → ℝ
  ε : Fin tower.numBlocks → ℝ
  μ_pos : ∀ b : Fin tower.numBlocks, tieLength ≤ b.val → 0 < μ b
  ε_pos : ∀ b : Fin tower.numBlocks, tieLength ≤ b.val → 0 < ε b

  breadth_eq : ∀ p : tower.Index, tieLength ≤ p.1.val → tower.breadthAt F p = ((β p.1 + (p.2.val : ℝ) * φ' : ℝ) : EReal)

  differentials_orthogonal : ∀ b : Fin tower.numBlocks, tieLength ≤ b.val →
                          (∀ t, differentialVal (tower.stageField F b) (boundedDifferential (tower.stageField F b) (tower.generator b t)) = tower.breadthAt F ⟨b, t⟩) ∧
                          ∀ h : Fin (tower.blockLen b) → Ω, differentialVal (tower.stageField F b) (∑ t, h t • boundedDifferential (tower.stageField F b) (tower.generator b t)) =
                            ⨅ t, (addVal (h t) + differentialVal (tower.stageField F b) (boundedDifferential (tower.stageField F b) (tower.generator b t)))

  blockConst_mem : ∀ p : tower.Index, tieLength ≤ p.1.val → blockConst p ∈ residueCoordAlgClosure F ∧
                (blockConst p ≠ 0 → ((tower.blockLen p.1 : ℝ) - (p.2.val : ℝ)) * φ' ∈ divisibleValueGroup K)

namespace AdaptedTowerData
variable {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D)

noncomputable abbrev tieField : IntermediateField k Ω := A.tower.stageField F A.tieLength

noncomputable def fixedSplitting : Derivation k Ω Ω := by
  classical exact
  if A.tieLength = 0 then splitDerivationNoTie A.natChart A.xResidue A.tResidue D else splitDerivationTie A.natChart A.tieLength (singletonBlockElem A.tower (A.tieLength - 1)) D

noncomputable abbrev topField : IntermediateField k Ω := A.tower.stageField F A.tower.numBlocks

end AdaptedTowerData

def AdaptedTowerData.LieDerivativeBounds {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D) : Prop :=
  ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → ∀ ω : BoundedDifferentials A.tieField,
    ω - boundedDifferential A.tieField (A.tower.elemAt p) ∈ spanDifferentials A.tieField (A.tower.stageField F p.1) →
    A.tower.breadthAt F p - ((A.ε p.1 : ℝ) : EReal) < differentialVal A.tieField ω →
    A.tower.breadthAt F p + ((A.φ' + A.μ p.1 : ℝ) : EReal) ≤
      differentialVal (A.tower.stageField F p.1) (restrictForm A.tieField (A.tower.stageField F p.1) (lieDerivative A.tieField A.fixedSplitting ω) -
                     boundedDifferential (A.tower.stageField F p.1) (nextTowerElem F A.tower A.blockConst A.φ' p))

def IsAdapted {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D) : Prop := A.LieDerivativeBounds

def GoodChartExists (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (D : Derivation k Ω Ω) (A : AdaptedTowerData F D), IsAdapted A →
  ∀ Dsh : Derivation k A.topField A.topField,
    ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => D h - (Dsh h : Ω)) →
  ∀ e₀ : ℝ, 0 < e₀ →
  ∀ Q : ℝ → RequirementRules A.tower, (∀ γ, (Q γ).IsAdmissible F) →
    (∀ γ γ' j, 1 ≤ j → (Q γ).required j = (Q γ').required j ∧ (Q γ).latticeExponents j = (Q γ').latticeExponents j ∧
      (Q γ).maxIdealExponents j = (Q γ').maxIdealExponents j ∧ (Q γ).residueConstants j = (Q γ').residueConstants j) →
  ∃ R : TowerChart F A.tower, R.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup K ∧ γ ∈ R.lattice ∧ A.φ ≤ γ ∧ γ < A.φ + e₀ ∧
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

theorem isAdapted_of_numBlocks_eq_zero {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D)
    (h : A.tower.numBlocks = 0) : IsAdapted A := by
  intro p
  exact absurd p.1.2 (by omega)

end Foliation.AllRanks.Local.DenseTowers
