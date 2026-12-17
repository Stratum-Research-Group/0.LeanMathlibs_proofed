import Foliation.AllRanks.Local.TerminalCase.Statement.CoordinateData

universe u

namespace Foliation.AllRanks.Local.TerminalCase.Statement

open Curves.Local.Derivations Curves.Local.ThickTowers Local.Statement Splitting Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def DerivNormIsLatticeNorm (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (D : TerminalCoordData k Ω Ξ), D.IsTerminalData F →
    (∀ X : Fin D.algebroid.ρ → Ω, X ≠ 0 → ∃ γ ∈ divisibleValueGroup K, D.tauSeminorm F X = ((γ : ℝ) : EReal)) ∧
    (∀ (h : Ω) (X : Fin D.algebroid.ρ → Ω), h ≠ 0 → D.tauSeminorm F (h • X) = addVal h + D.tauSeminorm F X) ∧
    (∀ X Y : Fin D.algebroid.ρ → Ω, min (D.tauSeminorm F X) (D.tauSeminorm F Y) ≤ D.tauSeminorm F (X + Y)) ∧
    (∃ P : Matrix (Fin D.algebroid.ρ) (Fin D.algebroid.ρ) Ω, D.IsTauLatticeBasis F P) ∧
    ∀ P : Matrix (Fin D.algebroid.ρ) (Fin D.algebroid.ρ) Ω, D.IsTauLatticeBasis F P →
      ∀ c : Fin D.algebroid.ρ → Ω, D.tauSeminorm F (c ᵥ* P) = ⨅ j, addVal (c j)

def ConnectionBasisBoundedByNorm (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (D : TerminalCoordData k Ω Ξ), D.IsTerminalData F →
    ∀ X : Fin D.algebroid.ρ → Ω, X ≠ 0 →
      (∀ a : Fin D.decomp₁.numPieces, ∃ P : Matrix (Fin (D.decomp₁.pieceDim a)) (Fin (D.decomp₁.pieceDim a)) Ω, IsUnit P.det ∧
        EntriesValueGe (Statement.gaugeTransform (D.algebroid.anchor X) (∑ j, X j • D.decomp₁.pieceMatrix a j) P) (D.tauSeminorm F X)) ∧
      (∀ a : Fin D.decomp₂.numPieces, ∃ P : Matrix (Fin (D.decomp₂.pieceDim a)) (Fin (D.decomp₂.pieceDim a)) Ω, IsUnit P.det ∧
        EntriesValueGe (Statement.gaugeTransform (D.algebroid.anchor X) (∑ j, X j • D.decomp₂.pieceMatrix a j) P) (D.tauSeminorm F X))

def DerivNormInvariant (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (D : TerminalCoordData k Ω Ξ), D.IsTerminalData F →
    (∀ σ ∈ decompositionGroup K, ∀ X X' : Fin D.algebroid.ρ → Ω, IsCoeffwiseGaloisImage K σ X X' → D.tauSeminorm F X' = D.tauSeminorm F X) ∧
    ∀ (ch : Multiplicative Ξ →* Ωˣ) (X : Fin D.algebroid.ρ → Ω), D.tauSeminorm F (characterActionByDegree ch D.degree X) = D.tauSeminorm F X

def CharacterStableLatticeIsGraded (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] [DecidableEq Ξ] (q : ℕ) (deg : Fin q → Ξ)
    (P : Matrix (Fin q) (Fin q) Ω), IsUnit P.det →
    (∀ ch : Multiplicative Ξ →* Ωˣ,
      IsIntegralMatrix (P * Matrix.diagonal (fun l => ((ch (Multiplicative.ofAdd (deg l)) : Ωˣ) : Ω)) * P⁻¹)) →
    IsGradedLattice deg P

def TerminalFrameExists (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (D : TerminalCoordData k Ω Ξ), D.IsTerminalData F →
    ∃ fr : TerminalFrame D, fr.IsTerminalFrame F

def LatticeBasisIntegral (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (D : TerminalCoordData k Ω Ξ), D.IsTerminalData F →
    ∀ P : Matrix (Fin D.algebroid.ρ) (Fin D.algebroid.ρ) Ω, D.IsTauLatticeBasis F P →
      (∀ j, D.tauSeminorm F (P j) = 0 ∧ 0 ≤ D.algebroid.anchorOrder (P j) ∧ (∀ l, ‖D.boundaryLogCoeff F (P j) l‖ ≤ 1) ∧ (∀ q, ‖D.transcendentalCoordCoeff F (P j) q‖ ≤ 1) ∧
        (∀ i, ‖D.algebroid.boundaryCoeffApply (P j) i‖ ≤ 1) ∧ (∀ a, ‖D.decomp₁.twistFormApply a (P j)‖ ≤ 1) ∧ (∀ a, ‖D.decomp₂.twistFormApply a (P j)‖ ≤ 1)) ∧
      ∃ c : Fin D.algebroid.ρ → Fin D.algebroid.ρ → Fin D.algebroid.ρ → Ω, (∀ i j l, ‖c i j l‖ ≤ 1) ∧
        ∀ i j, D.algebroid.bracket (P i) (P j) = ∑ l, c i j l • P l

def ScaledFrameIsTowerData (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (D : TerminalCoordData k Ω Ξ), D.IsTerminalData F →
    ∀ fr : TerminalFrame D, fr.IsTerminalFrame F →
      ∃ (abar : Fin D.algebroid.ρ → Fin F.valueRank → Ω) (bbar : Fin D.algebroid.ρ → Fin F.residueTrdeg → Ω), RescaledDerivationData F D.algebroid.ρ fr.frameExponent fr.frameAnchor abar bbar

def BaseChartExists (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (T : BlockTower Ω) (ρ : ℕ) (gam : Fin ρ → ℝ) (g : T.Index → ℝ), T.IsMaximalThick F →
    (∀ i, gam i ∈ divisibleValueGroup K) →
    (∀ p, g p ∈ AddSubmonoid.closure (Set.range gam) ∧ F.valuePow (-(g p)) * T.elemAt p ∈ K) →
    ∀ η : ℝ, 0 < η → ∃ R0 : TowerChart F T, R0.IsTowerChart ∧ R0.totalGap < ((η : ℝ) : EReal) ∧ (∀ i, gam i ∈ R0.lattice) ∧
      ∀ p, F.valuePow (-(g p)) * R0.center p ∈ henselizationField K

noncomputable def rescaledRules {K : IntermediateField k Ω} (F : MonomialFrame K) {T : BlockTower Ω} (g : T.Index → ℝ)
    (Q : RequirementRules (rescaledTower F T g)) : RequirementRules T :=
  let sh : (T.Index → Ω × ℝ) → ((rescaledTower F T g).Index → Ω × ℝ) :=
    fun d p => (F.valuePow (-(g p)) * (d p).1, (d p).2 - g p)
  ⟨fun j d => Q.required j (sh d), fun j d => Q.latticeExponents j (sh d), fun j d => Q.maxIdealExponents j (sh d), fun j d => Q.residueConstants j (sh d)⟩

def RescaledTowerCharts (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (T : BlockTower Ω) (g : T.Index → ℝ), (∀ p, g p ∈ divisibleValueGroup K) →
    (∀ j, (rescaledTower F T g).stageField F j = T.stageField F j) ∧
    (∀ p : T.Index, (rescaledTower F T g).breadthAt F p = T.breadthAt F p - ((g p : ℝ) : EReal)) ∧
    (T.IsBlockTower F ↔ (rescaledTower F T g).IsBlockTower F) ∧ (T.IsMaximalThick F ↔ (rescaledTower F T g).IsMaximalThick F) ∧
    (∀ c : TowerChart F T, c.IsTowerChart → (∀ p, g p ∈ c.lattice) →
      (rescaledChart c g).IsTowerChart ∧ (∀ j, (rescaledChart c g).stageRing j = c.stageRing j) ∧ (∀ p : T.Index, (rescaledChart c g).normalizedCoord p = c.normalizedCoord p) ∧
        (rescaledChart c g).totalGap = c.totalGap ∧
        ∀ Q : RequirementRules (rescaledTower F T g), ((rescaledRules F g Q).Meets c ↔ Q.Meets (rescaledChart c g))) ∧
    (∀ c : TowerChart F T, (rescaledChart c g).IsTowerChart → (∀ p, g p ∈ c.lattice) → c.IsTowerChart) ∧
    ∀ Q : RequirementRules (rescaledTower F T g), Q.IsAdmissible F → (rescaledRules F g Q).IsAdmissible F

def StableLatticesExist (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] [DecidableEq Ξ] (D : TerminalCoordData k Ω Ξ), D.IsTerminalData F →
    ∀ fr : TerminalFrame D, fr.IsTerminalFrame F → ∃ L : StableLattices D, L.IsStableLattices F fr

def RefinedBasesIntegral (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] [DecidableEq Ξ] (D : TerminalCoordData k Ω Ξ), D.IsTerminalData F →
    ∀ fr : TerminalFrame D, fr.IsTerminalFrame F → ∀ L : StableLattices D, L.IsStableLattices F fr →
    ∀ Z : RefinedBases D, Z.IsRefinedBases (K := K) L →
      SameRowLattice L.latticeBasis₁ (monomialDiagonal F L.adaptedExponent₁ * Z.refinedBasis₁) ∧ SameRowLattice L.latticeBasis₂ (monomialDiagonal F L.adaptedExponent₂ * Z.refinedBasis₂) ∧
      ∀ j, IsIntegralMatrix (Statement.gaugeTransform (fr.scaledFrameAnchor F j) (D.module₁.connMatrixAt (fr.scaledFrameMatrix F j)) (monomialDiagonal F L.adaptedExponent₁ * Z.refinedBasis₁)) ∧
        IsIntegralMatrix (Statement.gaugeTransform (fr.scaledFrameAnchor F j) (D.module₂.connMatrixAt (fr.scaledFrameMatrix F j)) (monomialDiagonal F L.adaptedExponent₂ * Z.refinedBasis₂)) ∧
        (∀ i q, Statement.gaugeTransform (fr.scaledFrameAnchor F j) (D.module₁.connMatrixAt (fr.scaledFrameMatrix F j)) (monomialDiagonal F L.adaptedExponent₁ * Z.refinedBasis₁) i q =
          F.valuePow (L.adaptedExponent₁ i - L.adaptedExponent₁ q) * Statement.gaugeTransform (fr.scaledFrameAnchor F j) (D.module₁.connMatrixAt (fr.scaledFrameMatrix F j)) Z.refinedBasis₁ i q +
            if i = q then fr.logDerivOfMonomial F j (L.adaptedExponent₁ i) else 0) ∧
        (∀ i q, Statement.gaugeTransform (fr.scaledFrameAnchor F j) (D.module₂.connMatrixAt (fr.scaledFrameMatrix F j)) (monomialDiagonal F L.adaptedExponent₂ * Z.refinedBasis₂) i q =
          F.valuePow (L.adaptedExponent₂ i - L.adaptedExponent₂ q) * Statement.gaugeTransform (fr.scaledFrameAnchor F j) (D.module₂.connMatrixAt (fr.scaledFrameMatrix F j)) Z.refinedBasis₂ i q +
            if i = q then fr.logDerivOfMonomial F j (L.adaptedExponent₂ i) else 0) ∧
        ∀ g ∈ divisibleValueGroup K, ‖fr.logDerivOfMonomial F j g‖ ≤ 1

end Foliation.AllRanks.Local.TerminalCase.Statement
