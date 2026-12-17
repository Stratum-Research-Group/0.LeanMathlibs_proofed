import Foliation.Curves.Local.ThickTowers.GoodRescalingWithSplitting
namespace Foliation.AllRanks.Local.Statement end Foliation.AllRanks.Local.Statement

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Curves.Local.Derivations Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def _root_.Foliation.AllRanks.Local.Statement.DerivationOrderStrict (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ D ∈ Curves.Local.Derivations.boundedDerivations k Ω, derivationOrder D < derivationOrderOn (frameFieldAlgClosure F) (fun a => D a) →
    ∀ h : Ω, h ≠ 0 → derivationOrder D + addVal h < addVal (D h)

def _root_.Foliation.AllRanks.Local.Statement.ExistsChartRescalingDerivation (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ D ∈ Curves.Local.Derivations.boundedDerivations k Ω, ∀ φ : ℝ, derivationOrder D = (φ : EReal) → (φ : EReal) < derivationOrderOn (frameFieldAlgClosure F) (fun a => D a) →
  ∃ (T : BlockTower Ω) (i : ℕ) (hi : i - 1 < T.numBlocks) (τ : ℝ), T.IsMaximalThick F ∧ 0 < i ∧
    (∀ b : Fin T.numBlocks, b.val < i → T.blockLen b = 1 ∧ singletonBlockElem T b.val ∈ K) ∧ 0 < τ ∧
    ∀ Dsh : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks),
      ((φ + τ + 1 : ℝ) : EReal) ≤ derivationOrderOn (T.stageField F T.numBlocks) (fun h => D h - (Dsh h : Ω)) →
    ∀ e₀ : ℝ, 0 < e₀ → ∀ η₁ : ℝ, 0 < η₁ →
    ∀ Q : ℝ → RequirementRules T, (∀ γ, (Q γ).IsAdmissible F) →
      (∀ γ γ' j, 1 ≤ j → (Q γ).required j = (Q γ').required j ∧ (Q γ).latticeExponents j = (Q γ').latticeExponents j ∧
        (Q γ).maxIdealExponents j = (Q γ').maxIdealExponents j ∧ (Q γ).residueConstants j = (Q γ').residueConstants j) →
    ∃ (R : TowerChart F T) (γ : ℝ), R.IsTowerChart ∧ (Q γ).Meets R ∧ R.totalGap < ((η₁ : ℝ) : EReal) ∧
      γ ∈ divisibleValueGroup K ∧ γ ∈ R.lattice ∧ φ < γ ∧ γ < φ + e₀ ∧
      ∃ V ∈ R.logDerivations, (∀ h : T.stageField F T.numBlocks, (V h : Ω) = F.valuePow (-γ) * (Dsh h : Ω)) ∧
        ∀ t : Fin (T.blockLen ⟨i - 1, hi⟩),
          (γ : EReal) = (φ : EReal) + (T.breadthAt F ⟨⟨i - 1, hi⟩, t⟩ - ((R.radius ⟨⟨i - 1, hi⟩, t⟩ : ℝ) : EReal)) ∧
          ∃ s : T.stageField F T.numBlocks, (s : Ω) = R.normalizedCoord ⟨⟨i - 1, hi⟩, t⟩ ∧ (V s : Ω) ≠ 0 ∧
            (V s : Ω) ∈ R.stageRing T.numBlocks ∧ (V s : Ω)⁻¹ ∈ R.stageRing T.numBlocks

def _root_.Foliation.AllRanks.Local.Statement.ExistsCentreSeparatingConjugates (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (E : IntermediateField k Ω) (y : Ω) (ρ : ℝ),
    (∃ a₀ ∈ relAlgClosure E, ((ρ : ℝ) : EReal) < addVal (y - a₀)) →
    ∃ a ∈ relAlgClosure E, ((ρ : ℝ) : EReal) < addVal (y - a) ∧
      ∀ a' : Ω, Polynomial.aeval a' (minpoly E a) = 0 → a' ≠ a → addVal (a - a') ≤ ((ρ : ℝ) : EReal)

open Classical in

noncomputable def _root_.Foliation.AllRanks.Local.Statement.recentre {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω} (c : TowerChart F T) (p : T.Index)
    (a₁ : Ω) : TowerChart F T :=
  { c with center := Function.update c.center p a₁ }

def _root_.Foliation.AllRanks.Local.Statement.RecentringPreservesChart (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ T : BlockTower Ω, T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart → ∀ (p : T.Index) (a₁ : Ω),
    a₁ ∈ T.stageField F p.1.val → ((c.radius p : ℝ) : EReal) < addVal (T.elemAt p - a₁) →
    (a₁ = c.center p ∨ c.IsMonomialTimesUnit p.1.val (addValReal ((c.center p - a₁) / F.valuePow (c.radius p))) ((c.center p - a₁) / F.valuePow (c.radius p))) →
    (Statement.recentre c p a₁).IsTowerChart ∧ (∀ j, (Statement.recentre c p a₁).stageRing j = c.stageRing j) ∧ (Statement.recentre c p a₁).logDerivations = c.logDerivations ∧
      (Statement.recentre c p a₁).totalGap = c.totalGap ∧
      ∀ V ∈ c.logDerivations, ∀ s s' : T.stageField F T.numBlocks, (s : Ω) = c.normalizedCoord p → (s' : Ω) = (Statement.recentre c p a₁).normalizedCoord p →
        ((V s' : T.stageField F T.numBlocks) : Ω) - ((V s : T.stageField F T.numBlocks) : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)

structure _root_.Foliation.AllRanks.Local.Statement.RescaledDerivationData {K : IntermediateField k Ω} (F : MonomialFrame K) (ρ : ℕ) (gam : Fin ρ → ℝ)
    (D0 : Fin ρ → Derivation k Ω Ω) (abar : Fin ρ → Fin F.valueRank → Ω) (bbar : Fin ρ → Fin F.residueTrdeg → Ω) : Prop where
  exponent_mem_divisibleValueGroup : ∀ i, gam i ∈ divisibleValueGroup K
  derivation_mem_boundedDerivations : ∀ i, D0 i ∈ Curves.Local.Derivations.boundedDerivations k Ω
  derivation_commutes_galois : ∀ i, ∀ σ ∈ decompositionGroup K, ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (D0 i h) (D0 i h')
  phi_rescaled_nonneg : ∀ i, 0 ≤ derivationOrder (F.valuePow (gam i) • D0 i)
  logDerivResidue_spec : ∀ i l, abar i l ∈ residueCoordAlgClosure F ∧ ‖F.valuePow (gam i) * D0 i (F.valueCoord l) / F.valueCoord l - abar i l‖ < 1
  derivResidue_spec : ∀ i q, bbar i q ∈ residueCoordAlgClosure F ∧ ‖F.valuePow (gam i) * D0 i (F.residueCoord q) - bbar i q‖ < 1

def _root_.Foliation.AllRanks.Local.Statement.ExistsThickTowerForRescaledDerivations (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (ρ : ℕ) (gam : Fin ρ → ℝ) (D0 : Fin ρ → Derivation k Ω Ω) (abar : Fin ρ → Fin F.valueRank → Ω)
    (bbar : Fin ρ → Fin F.residueTrdeg → Ω), Statement.RescaledDerivationData F ρ gam D0 abar bbar →
  ∃ (T : BlockTower Ω) (g : T.Index → ℝ) (τ₀ η₀ : ℝ), T.IsMaximalThick F ∧
    (∀ p, g p ∈ AddSubmonoid.closure (Set.range gam) ∧ F.valuePow (-(g p)) * T.elemAt p ∈ K) ∧
    0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < η₀ ∧
    ∀ R0 : TowerChart F T, R0.IsTowerChart → R0.totalGap < ((η₀ : ℝ) : EReal) →
    ∀ Dsh : Fin ρ → Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks),
      (∀ i, ((τ₀ + 1 : ℝ) : EReal) ≤
        derivationOrderOn (T.stageField F T.numBlocks) (fun h => F.valuePow (gam i) * D0 i h - (Dsh i h : Ω))) →
    ∀ Q : RequirementRules T, Q.IsAdmissible F →
    ∃ R : TowerChart F T, R.IsTowerChart ∧ Q.Meets R ∧
      R0.lattice ≤ R.lattice ∧ R0.residueField ≤ R.residueField ∧ (∀ p, R0.normalizedCoord p ∈ R.stageRing T.numBlocks) ∧ (∀ i, gam i ∈ R.lattice) ∧
      ∀ i, Dsh i ∈ R.logDerivations ∧
        (∀ (p : T.Index) (s : T.stageField F T.numBlocks), (s : Ω) = R.normalizedCoord p → ((Dsh i s : T.stageField F T.numBlocks) : Ω) ∈ normLtOneInSubalgebra (R.stageRing T.numBlocks)) ∧
        (∀ (l : Fin F.valueRank) (s : T.stageField F T.numBlocks), (s : Ω) = R.monomial l →
          ∃ cq : Fin F.valueRank → ℚ, R.exponent l = ∑ j, (cq j : ℝ) * addValReal (F.valueCoord j) ∧
            (∑ j, (cq j : Ω) * abar i j) ∈ R.residueField ∧
            ((Dsh i s : T.stageField F T.numBlocks) : Ω) / (s : Ω) - ∑ j, (cq j : Ω) * abar i j ∈ normLtOneInSubalgebra (R.stageRing T.numBlocks)) ∧
        (∀ (q : Fin F.residueTrdeg) (s : T.stageField F T.numBlocks), (s : Ω) = F.residueCoord q →
          bbar i q ∈ R.residueField ∧ ((Dsh i s : T.stageField F T.numBlocks) : Ω) - bbar i q ∈ normLtOneInSubalgebra (R.stageRing T.numBlocks))

end Foliation.AllRanks.Local.GoodLocus
