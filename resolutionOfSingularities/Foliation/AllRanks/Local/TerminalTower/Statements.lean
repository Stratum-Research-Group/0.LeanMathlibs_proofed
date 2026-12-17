import Foliation.AllRanks.Local.Statement.ValuativeDerivations

universe u

namespace Foliation.AllRanks.Local.TerminalTower

open Curves.Local.Derivations Curves.Local.ThickTowers Finset

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

def blockMatrixComb (T : BlockTower Ω) (c : (p : T.Index) → Fin (T.blockLen p.1) → Ω) (z : T.Index → Ω) (p : T.Index) : Ω :=
  ∑ s : Fin (T.blockLen p.1), c p s * z ⟨p.1, s⟩

structure TerminalTowerSystem (F : MonomialFrame K) (ρ : ℕ) (gam : Fin ρ → ℝ) (D0 : Fin ρ → Derivation k Ω Ω)
    (abar : Fin ρ → Fin F.valueRank → Ω) (bbar : Fin ρ → Fin F.residueTrdeg → Ω) : Type u where
  tower : BlockTower Ω
  maxThick : tower.IsMaximalThick F
  exponent : tower.Index → ℝ
  exponent_mem_closure : ∀ p, exponent p ∈ AddSubmonoid.closure (Set.range gam)
  xpow_neg_mul_mem : ∀ p, F.valuePow (-(exponent p)) * tower.elemAt p ∈ K
  τ : ℝ
  hτ : 0 < τ
  hτ1 : τ ≤ 1
  tau_le_nu_coord_x : ∀ i l, (τ : EReal) ≤ addVal (F.valuePow (gam i) * D0 i (F.valueCoord l) / F.valueCoord l - abar i l)
  tau_le_nu_coord_t : ∀ i q, (τ : EReal) ≤ addVal (F.valuePow (gam i) * D0 i (F.residueCoord q) - bbar i q)
  splitTower : BlockTower Ω
  splitTower_maxThick : splitTower.IsMaximalThick F
  splitTower_mem : ∀ p, splitTower.elemAt p ∈ K
  splitChart : TowerChart F splitTower
  splitChart_isChart : splitChart.IsTowerChart
  splitChart_eta_lt : splitChart.totalGap < ((τ / 4 : ℝ) : EReal)
  splitChart_center_mem_Kh : ∀ p, splitChart.center p ∈ henselizationField K
  β : Fin tower.numBlocks → ℝ
  coeff : Fin ρ → (p : tower.Index) → Fin (tower.blockLen p.1) → Ω
  μ : Fin tower.numBlocks → ℝ
  ε : Fin tower.numBlocks → ℝ
  μ_pos : ∀ b, 0 < μ b
  ε_pos : ∀ b, 0 < ε b

  breadth_eq : ∀ p : tower.Index, tower.breadthAt F p = ((β p.1 : ℝ) : EReal)

  orthogonal_differentials : ∀ b : Fin tower.numBlocks, (∀ t, differentialVal (tower.stageField F b) (boundedDifferential (tower.stageField F b) (tower.generator b t)) = tower.breadthAt F ⟨b, t⟩) ∧
                          ∀ h : Fin (tower.blockLen b) → Ω, differentialVal (tower.stageField F b) (∑ t, h t • boundedDifferential (tower.stageField F b) (tower.generator b t)) =
                            ⨅ t, (addVal (h t) + differentialVal (tower.stageField F b) (boundedDifferential (tower.stageField F b) (tower.generator b t)))

  coeff_mem_residueCoordAlgClosure : ∀ i p s, coeff i p s ∈ residueCoordAlgClosure F

namespace TerminalTowerSystem

variable {F : MonomialFrame K} {ρ : ℕ} {gam : Fin ρ → ℝ} {D0 : Fin ρ → Derivation k Ω Ω}
  {abar : Fin ρ → Fin F.valueRank → Ω} {bbar : Fin ρ → Fin F.residueTrdeg → Ω}
  (A : TerminalTowerSystem F ρ gam D0 abar bbar)

noncomputable abbrev topField : IntermediateField k Ω := A.tower.stageField F A.tower.numBlocks

noncomputable def splitting (i : Fin ρ) : Derivation k Ω Ω :=
  splitDerivationNoTie A.splitChart (abar i) (bbar i) (F.valuePow (gam i) • D0 i)

def LieNextCondition (i : Fin ρ) (E : Derivation k Ω Ω) (μ ε : Fin A.tower.numBlocks → ℝ) : Prop :=
  ∀ p : A.tower.Index, ∀ ω : BoundedDifferentials (frameFieldAlgClosure F),
    ω - boundedDifferential (frameFieldAlgClosure F) (A.tower.elemAt p) ∈ spanDifferentials (frameFieldAlgClosure F) (A.tower.stageField F p.1) →
    A.tower.breadthAt F p - ((ε p.1 : ℝ) : EReal) < differentialVal (frameFieldAlgClosure F) ω →
    A.tower.breadthAt F p + ((μ p.1 : ℝ) : EReal) ≤
      differentialVal (A.tower.stageField F p.1) (restrictForm (frameFieldAlgClosure F) (A.tower.stageField F p.1) (lieDerivative (frameFieldAlgClosure F) E ω) -
                     boundedDifferential (A.tower.stageField F p.1) (blockMatrixComb A.tower (A.coeff i) A.tower.elemAt p))

def AllLieNextConditions : Prop := ∀ i, A.LieNextCondition i (A.splitting i) A.μ A.ε

noncomputable def muMin : ℝ := minMu (fun b : Fin A.tower.numBlocks => A.μ b) (A.τ / 2) A.τ

noncomputable def epsMin : ℝ := minEps (fun b : Fin A.tower.numBlocks => A.ε b) (A.τ / 2)

noncomputable def etaBound : ℝ := Min.min A.epsMin (A.muMin / 10)

noncomputable def extendDerivation (Dsh : Derivation k A.topField A.topField) : Derivation k Ω Ω := by
  classical exact
  if h : ∃ θ : Derivation k Ω Ω, θ ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧ ∀ a : A.topField, θ a = (Dsh a : Ω) then h.choose else 0

noncomputable def splittingBy (R0 : TowerChart F A.tower) (i : Fin ρ) (Dsh : Derivation k A.topField A.topField) :
    Derivation k Ω Ω :=
  splitDerivationNoTie R0 (abar i) (bbar i) (A.extendDerivation Dsh)

noncomputable def residual (R0 : TowerChart F A.tower) (i : Fin ρ) (E : Derivation k Ω Ω) (p : A.tower.Index) : Ω :=
  E (chartRemainder R0 p) - blockMatrixComb A.tower (A.coeff i) (chartRemainder R0) p

end TerminalTowerSystem

def AdmissibleBlockPattern {F : MonomialFrame K} (T : BlockTower Ω) (R0 : TowerChart F T) (b : Fin T.numBlocks) (_d : T.Index → Ω × ℝ) :
    Set (BlockData Ω (T.blockLen b)) :=
  {db | IsBlockData K (T.stageField F b) (T.generator b) db ∧ (∀ t, R0.radius ⟨b, t⟩ ≤ db.radius t) ∧
    ∀ t t' : Fin (T.blockLen b), db.radius t' = db.radius t}

def ChartNormalForm {F : MonomialFrame K} {ρ : ℕ} (gam : Fin ρ → ℝ) (abar : Fin ρ → Fin F.valueRank → Ω) (bbar : Fin ρ → Fin F.residueTrdeg → Ω)
    {T : BlockTower Ω} (R : TowerChart F T) (i : Fin ρ) (Dsh : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) : Prop :=
  gam i ∈ R.lattice ∧ Dsh ∈ R.logDerivations ∧
    (∀ (p : T.Index) (s : T.stageField F T.numBlocks), (s : Ω) = R.normalizedCoord p → ((Dsh s : T.stageField F T.numBlocks) : Ω) ∈ normLtOneInSubalgebra (R.stageRing T.numBlocks)) ∧
    (∀ (l : Fin F.valueRank) (s : T.stageField F T.numBlocks), (s : Ω) = R.monomial l →
      ∃ cq : Fin F.valueRank → ℚ, R.exponent l = ∑ j, (cq j : ℝ) * addValReal (F.valueCoord j) ∧
        (∑ j, (cq j : Ω) * abar i j) ∈ R.residueField ∧
        ((Dsh s : T.stageField F T.numBlocks) : Ω) / (s : Ω) - ∑ j, (cq j : Ω) * abar i j ∈ normLtOneInSubalgebra (R.stageRing T.numBlocks)) ∧
    (∀ (q : Fin F.residueTrdeg) (s : T.stageField F T.numBlocks), (s : Ω) = F.residueCoord q →
      bbar i q ∈ R.residueField ∧ ((Dsh s : T.stageField F T.numBlocks) : Ω) - bbar i q ∈ normLtOneInSubalgebra (R.stageRing T.numBlocks))

def TerminalTowerExists (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (ρ : ℕ) (gam : Fin ρ → ℝ) (D0 : Fin ρ → Derivation k Ω Ω) (abar : Fin ρ → Fin F.valueRank → Ω)
    (bbar : Fin ρ → Fin F.residueTrdeg → Ω), Statement.RescaledDerivationData F ρ gam D0 abar bbar →
  ∃ A : TerminalTowerSystem F ρ gam D0 abar bbar, A.AllLieNextConditions

def SharpSplittingEstimates (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (ρ : ℕ) (gam : Fin ρ → ℝ) (D0 : Fin ρ → Derivation k Ω Ω) (abar : Fin ρ → Fin F.valueRank → Ω)
    (bbar : Fin ρ → Fin F.residueTrdeg → Ω), Statement.RescaledDerivationData F ρ gam D0 abar bbar →
  ∀ A : TerminalTowerSystem F ρ gam D0 abar bbar, A.AllLieNextConditions →
  ∀ R0 : TowerChart F A.tower, R0.IsTowerChart → ∀ η₀ : ℝ, R0.totalGap = (η₀ : EReal) → η₀ < A.etaBound →
  ∀ (i : Fin ρ) (Dsh : Derivation k A.topField A.topField),
    ((A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => F.valuePow (gam i) * D0 i h - (Dsh h : Ω)) →

  0 < A.muMin ∧ 0 < A.epsMin ∧ A.muMin ≤ A.τ / 4 ∧ 0 ≤ η₀ ∧
  (∀ p : A.tower.Index, A.tower.breadthAt F p - (η₀ : EReal) ≤ ((R0.radius p : ℝ) : EReal) ∧
    ((R0.radius p : ℝ) : EReal) < addVal (chartRemainder R0 p)) ∧

  A.extendDerivation Dsh ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧ (∀ a : A.topField, A.extendDerivation Dsh a = (Dsh a : Ω)) ∧
  ((A.τ + 1 : ℝ) : EReal) ≤ derivationOrder (F.valuePow (gam i) • D0 i - A.extendDerivation Dsh) ∧
  A.splittingBy R0 i Dsh ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧
  (∀ a ∈ A.topField, A.splittingBy R0 i Dsh a ∈ A.topField) ∧
  (∀ a ∈ frameFieldAlgClosure F, A.splittingBy R0 i Dsh a ∈ frameFieldAlgClosure F) ∧
  (∀ l, A.splittingBy R0 i Dsh (F.valueCoord l) = abar i l * F.valueCoord l) ∧
  (∀ q, A.splittingBy R0 i Dsh (F.residueCoord q) = bbar i q) ∧
  0 ≤ derivationOrder (A.splittingBy R0 i Dsh) ∧
  A.splittingBy R0 i Dsh - A.splitting i ∈ boundedDerivationsKilling (frameFieldAlgClosure F) ∧
  ((A.τ / 2 : ℝ) : EReal) ≤ derivationOrder (A.splittingBy R0 i Dsh - A.splitting i) ∧
  A.LieNextCondition i (A.splittingBy R0 i Dsh) (fun _ => A.muMin) (fun _ => A.epsMin) ∧

  ∀ p : A.tower.Index, ∃ hr : A.residual R0 i (A.splittingBy R0 i Dsh) p ∈ A.topField,
    A.tower.breadthAt F p + ((A.muMin : ℝ) : EReal) ≤
      differentialVal (A.tower.stageField F p.1) (boundedDifferential (A.tower.stageField F p.1) (A.residual R0 i (A.splittingBy R0 i Dsh) p)) ∧
    ∀ p' : A.tower.Index, p.1.val ≤ p'.1.val →
      A.tower.breadthAt F p + ((A.muMin - η₀ : ℝ) : EReal) ≤
        addVal ((R0.basisDerivation (.inr (.inr p')) ⟨A.residual R0 i (A.splittingBy R0 i Dsh) p, hr⟩ : A.topField) : Ω)

def ExistsRulesForNormalForm (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (ρ : ℕ) (gam : Fin ρ → ℝ) (D0 : Fin ρ → Derivation k Ω Ω) (abar : Fin ρ → Fin F.valueRank → Ω)
    (bbar : Fin ρ → Fin F.residueTrdeg → Ω), Statement.RescaledDerivationData F ρ gam D0 abar bbar →
  ∀ A : TerminalTowerSystem F ρ gam D0 abar bbar, A.AllLieNextConditions →
  ∀ R0 : TowerChart F A.tower, R0.IsTowerChart → R0.totalGap < ((A.etaBound : ℝ) : EReal) →
  ∀ (i : Fin ρ) (Dsh : Derivation k A.topField A.topField),
    ((A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => F.valuePow (gam i) * D0 i h - (Dsh h : Ω)) →
  ∃ Qi : RequirementRules A.tower, Qi.IsAdmissible F ∧
    ∀ R : TowerChart F A.tower, R.IsTowerChart → (∀ b, R.blockData b ∈ AdmissibleBlockPattern A.tower R0 b R.dataPairs) → Qi.Meets R →
      R0.lattice ≤ R.lattice ∧ R0.residueField ≤ R.residueField ∧ (∀ p, R0.normalizedCoord p ∈ R.stageRing A.tower.numBlocks) ∧ ChartNormalForm gam abar bbar R i Dsh

def ExistsChartMeetingRules (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ T : BlockTower Ω, T.IsMaximalThick F → (∀ (b : Fin T.numBlocks) (t t' : Fin (T.blockLen b)), T.breadthAt F ⟨b, t⟩ = T.breadthAt F ⟨b, t'⟩) →
  ∀ R0 : TowerChart F T, R0.IsTowerChart →
  ∀ (n : ℕ) (Q : Fin n → RequirementRules T), (∀ j, (Q j).IsAdmissible F) →
  ∃ R : TowerChart F T, R.IsTowerChart ∧ (∀ b, R.blockData b ∈ AdmissibleBlockPattern T R0 b R.dataPairs) ∧ (∀ j, (Q j).Meets R) ∧
    R0.lattice ≤ R.lattice ∧ R0.residueField ≤ R.residueField ∧ ∀ p, R0.normalizedCoord p ∈ R.stageRing T.numBlocks

def SplittingSemiInvariant (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (ρ : ℕ) (gam : Fin ρ → ℝ) (D0 : Fin ρ → Derivation k Ω Ω) (abar : Fin ρ → Fin F.valueRank → Ω)
    (bbar : Fin ρ → Fin F.residueTrdeg → Ω), Statement.RescaledDerivationData F ρ gam D0 abar bbar →
  ∀ (Tn : BlockTower Ω), Tn.IsMaximalThick F → (∀ p, Tn.elemAt p ∈ K) →
  ∀ cn : TowerChart F Tn, cn.IsTowerChart → (∀ p, cn.center p ∈ henselizationField K) →
  ∀ τ : ℝ, 0 < τ → cn.totalGap < ((τ / 4 : ℝ) : EReal) →
    (∀ i l, (τ : EReal) ≤ addVal (F.valuePow (gam i) * D0 i (F.valueCoord l) / F.valueCoord l - abar i l)) →
    (∀ i q, (τ : EReal) ≤ addVal (F.valuePow (gam i) * D0 i (F.residueCoord q) - bbar i q)) →
  ∀ (i : Fin ρ) (γ : ℝ), γ ∈ divisibleValueGroup K → ∀ h : Ω, F.valuePow (-γ) * h ∈ completionIn K →
    F.valuePow (-(γ + gam i)) * splitDerivationNoTie cn (abar i) (bbar i) (F.valuePow (gam i) • D0 i) h ∈ completionIn K

end Foliation.AllRanks.Local.TerminalTower
