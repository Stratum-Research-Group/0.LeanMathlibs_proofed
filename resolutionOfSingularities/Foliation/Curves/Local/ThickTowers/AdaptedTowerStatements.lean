import Foliation.Curves.Local.ThickTowers.ChartFacts
import Foliation.Curves.Local.ThickTowers.DifferentialForms

open scoped NNReal
open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

noncomputable def singletonBlockElem (T : BlockTower Ω) (b : ℕ) : Ω := by
  classical exact
  if h : b < T.numBlocks then (if h' : 0 < T.blockLen ⟨b, h⟩ then T.generator ⟨b, h⟩ ⟨0, h'⟩ else 0) else 0

section Split
variable {F : MonomialFrame K} {Tn : BlockTower Ω}

noncomputable def natLogDerivX (cn : TowerChart F Tn) (l : Fin F.valueRank) : Derivation k Ω Ω := by
  classical exact
  if h : ∃ θ : Derivation k Ω Ω, θ ∈ Derivations.boundedDerivations k Ω ∧ (∀ l', θ (F.valueCoord l') = if l = l' then F.valueCoord l else 0) ∧
      (∀ j, θ (F.residueCoord j) = 0) ∧ ∀ p, θ (cn.normalizedCoord p) = 0
  then h.choose else 0

noncomputable def lowPartNoTie (cn : TowerChart F Tn) (abar : Fin F.valueRank → Ω) (bbar : Fin F.residueTrdeg → Ω)
    (E : Derivation k Ω Ω) : Derivation k Ω Ω :=
  ∑ l, (E (F.valueCoord l) / F.valueCoord l - abar l) • natLogDerivX cn l + ∑ j, (E (F.residueCoord j) - bbar j) • basisDerivationExtension cn (.inr (.inl j))

noncomputable def splitDerivationNoTie (cn : TowerChart F Tn) (abar : Fin F.valueRank → Ω) (bbar : Fin F.residueTrdeg → Ω)
    (E : Derivation k Ω Ω) : Derivation k Ω Ω :=
  E - lowPartNoTie cn abar bbar E

noncomputable def lowPartTie (cn : TowerChart F Tn) (i : ℕ) (E : Derivation k Ω Ω) : Derivation k Ω Ω :=
  ∑ m, (E (cn.monomial m) / cn.monomial m) • basisDerivationExtension cn (.inl m) + ∑ j, E (F.residueCoord j) • basisDerivationExtension cn (.inr (.inl j)) +
    ∑ p ∈ univ.filter (fun p : Tn.Index => p.1.val + 1 < i), E (cn.normalizedCoord p) • basisDerivationExtension cn (.inr (.inr p))

noncomputable def splitFactorTie (cn : TowerChart F Tn) (i : ℕ) (w : Ω) (E : Derivation k Ω Ω) : Ω :=
  (E - lowPartTie cn i E) w

noncomputable def splitDerivationTie (cn : TowerChart F Tn) (i : ℕ) (w : Ω) (E : Derivation k Ω Ω) :
    Derivation k Ω Ω :=
  (splitFactorTie cn i w E)⁻¹ • (E - lowPartTie cn i E)

end Split

noncomputable def nextTowerElem (F : MonomialFrame K) (T : BlockTower Ω) (c : T.Index → Ω) (φ' : ℝ) (p : T.Index) : Ω := by
  classical exact
  if h : p.2.val + 1 < T.blockLen p.1 then T.generator p.1 ⟨p.2.val + 1, h⟩
  else ∑ s : Fin (T.blockLen p.1), c ⟨p.1, s⟩ * F.valuePow (((T.blockLen p.1 : ℝ) - (s.val : ℝ)) * φ') * T.generator p.1 s

structure AdaptedTowerData (F : MonomialFrame K) (D : Derivation k Ω Ω) : Type u where

  φ : ℝ
  mem_boundedDerivations : D ∈ Derivations.boundedDerivations k Ω
  ne_zero : D ≠ 0
  mapsTo_khat : ∀ h ∈ completionIn K, D h ∈ completionIn K
  hφ : derivationOrder D = (φ : EReal)

  tower : BlockTower Ω
  isMaxThick : tower.IsMaximalThick F
  elem_mem : ∀ p, tower.elemAt p ∈ K

  tieLength : ℕ
  tieLength_le : tieLength ≤ tower.numBlocks
  tieBlock_card_eq_one : ∀ b : Fin tower.numBlocks, b.val < tieLength → tower.blockLen b = 1
  phi_lt_derivationOrderOn_below_tie : ∀ m < tieLength, (φ : EReal) < derivationOrderOn (tower.stageField F m) (fun h => D h)
  derivationOrderOn_tieField_eq : derivationOrderOn (tower.stageField F tieLength) (fun h => D h) = (φ : EReal)

  τ : ℝ
  hτ : 0 < τ
  φ' : ℝ
  residueX : Fin F.valueRank → Ω
  residueT : Fin F.residueTrdeg → Ω

  noTie_spec : tieLength = 0 → φ = 0 ∧ φ' = 0 ∧
    (∀ l, residueX l ∈ residueCoordAlgClosure F ∧ (τ : EReal) ≤ addVal (D (F.valueCoord l) / F.valueCoord l - residueX l)) ∧
    (∀ j, residueT j ∈ residueCoordAlgClosure F ∧ (τ : EReal) ≤ addVal (D (F.residueCoord j) - residueT j))

  tie_spec : 0 < tieLength → (derivationOrderOn (tower.stageField F (tieLength - 1)) (fun h => D h) ≠ ⊤ →
      ((φ + τ : ℝ) : EReal) = derivationOrderOn (tower.stageField F (tieLength - 1)) (fun h => D h)) ∧
    breadth (tower.stageField F (tieLength - 1)) (singletonBlockElem tower (tieLength - 1)) = ((-φ' : ℝ) : EReal)

  splitTower : BlockTower Ω
  splitTower_isMaxThick : splitTower.IsMaximalThick F
  splitTower_elem_mem : ∀ p, splitTower.elemAt p ∈ K
  tieLength_le_splitTower : tieLength ≤ splitTower.numBlocks
  splitTower_tie : ∀ b : Fin splitTower.numBlocks, b.val < tieLength → splitTower.blockLen b = 1 ∧ singletonBlockElem splitTower b = singletonBlockElem tower b
  splitChart : TowerChart F splitTower
  splitChart_isChart : splitChart.IsTowerChart
  splitChart_eta_lt : splitChart.totalGap < ((τ / 4 : ℝ) : EReal)
  splitChart_centre_mem_kh : ∀ p, splitChart.center p ∈ henselizationField K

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

  blockConst_spec : ∀ p : tower.Index, tieLength ≤ p.1.val → blockConst p ∈ residueCoordAlgClosure F ∧
                 (blockConst p ≠ 0 → ((tower.blockLen p.1 : ℝ) - (p.2.val : ℝ)) * φ' ∈ divisibleValueGroup K)

namespace AdaptedTowerData
variable {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D)

noncomputable abbrev tieField : IntermediateField k Ω := A.tower.stageField F A.tieLength

noncomputable def splitDerivation : Derivation k Ω Ω := by
  classical exact
  if A.tieLength = 0 then splitDerivationNoTie A.splitChart A.residueX A.residueT D else splitDerivationTie A.splitChart A.tieLength (singletonBlockElem A.tower (A.tieLength - 1)) D

noncomputable abbrev topField : IntermediateField k Ω := A.tower.stageField F A.tower.numBlocks

end AdaptedTowerData

def AdaptedTowerData.LieDerivativeEstimate {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D) : Prop :=
  ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → ∀ ω : BoundedDifferentials A.tieField,
    ω - boundedDifferential A.tieField (A.tower.elemAt p) ∈ spanDifferentials A.tieField (A.tower.stageField F p.1) →
    A.tower.breadthAt F p - ((A.ε p.1 : ℝ) : EReal) < differentialVal A.tieField ω →
    A.tower.breadthAt F p + ((A.φ' + A.μ p.1 : ℝ) : EReal) ≤
      differentialVal (A.tower.stageField F p.1) (restrictForm A.tieField (A.tower.stageField F p.1) (lieDerivative A.tieField A.splitDerivation ω) -
                     boundedDifferential (A.tower.stageField F p.1) (nextTowerElem F A.tower A.blockConst A.φ' p))

def IsAdaptedTower {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D) : Prop := A.LieDerivativeEstimate

def ExistsGoodChartOfAdaptedTower (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (D : Derivation k Ω Ω) (A : AdaptedTowerData F D), IsAdaptedTower A →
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

def ExistsChartDerivationMonomialMultiple (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ T : BlockTower Ω, T.IsMaximalThick F → (∀ p, T.elemAt p ∈ K) →
  ∀ Dsh : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks), ∀ s ∈ divisibleValueGroup K,
    (s : EReal) < derivationOrderOn (T.stageField F T.numBlocks) (fun h => (Dsh h : Ω)) →
  ∀ Q : RequirementRules T, Q.IsAdmissible F →
  ∃ R : TowerChart F T, R.IsTowerChart ∧ Q.Meets R ∧ ∃ γ' : ℝ, γ' ∈ R.lattice ∧ F.valuePow γ' ∈ normLtOneInSubalgebra (R.stageRing T.numBlocks) ∧
    ∃ W ∈ R.logDerivations, ∀ h : T.stageField F T.numBlocks,
      F.valuePow (-s) * (Dsh h : Ω) = F.valuePow γ' * ((W h : T.stageField F T.numBlocks) : Ω)

theorem isAdaptedTower_of_J_eq_zero {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D)
    (h : A.tower.numBlocks = 0) : IsAdaptedTower A := by
  intro p
  exact absurd p.1.2 (by omega)

end Foliation.Curves.Local.ThickTowers
