import Foliation.AllRanks.Local.Splitting.AlgebroidModules

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers Statement Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

variable (Ω) in

def LatticeInterSubspaceSummand : Prop :=
  IsUltrametricDist Ω → ∀ (q : ℕ) (P : Matrix (Fin q) (Fin q) Ω), IsUnit P.det → ∀ M' : Submodule Ω (Fin q → Ω),
    ∃ E : Matrix (Fin (Module.finrank Ω M')) (Fin q) Ω, IsLatticeInterBasis P M' E ∧
      (∃ E₂ : Matrix (Fin (q - Module.finrank Ω M')) (Fin q) Ω, (∀ i, MemRowLattice P (E₂ i)) ∧
        ∀ w, MemRowLattice P w → ∃ c₁ c₂, IsIntegralVector c₁ ∧ IsIntegralVector c₂ ∧ w = c₁ ᵥ* E + c₂ ᵥ* E₂) ∧
      ∀ w ∈ M', ∀ c : Fin (Module.finrank Ω M') → Ω, w = c ᵥ* E → ∀ t : EReal,
        ((∀ j, t < addVal ((w ᵥ* P⁻¹) j)) → ∀ i, t < addVal (c i)) ∧
        ((∀ j, t ≤ addVal ((w ᵥ* P⁻¹) j)) → ∀ i, t ≤ addVal (c i))

variable (k Ω) in

def TraceChangeOfBasis : Prop :=
  ∀ (D : Derivation k Ω Ω) (q d : ℕ) (B : Matrix (Fin q) (Fin q) Ω) (E E' : Matrix (Fin d) (Fin q) Ω)
    (A A' T : Matrix (Fin d) (Fin d) Ω), LinearIndependent Ω E → IsUnit T.det → E' = T * E →
    entrywiseDeriv D E + E * B = A * E → entrywiseDeriv D E' + E' * B = A' * E' → A'.trace = A.trace + D T.det / T.det

variable (k Ω) in

def ConnMatrixValueGtOfLattice : Prop :=
  IsUltrametricDist Ω → ∀ (D : Derivation k Ω Ω) (s' : ℝ), (∀ h : Ω, h ≠ 0 → addVal h + ((s' : ℝ) : EReal) < addVal (D h)) →
    ∀ (q : ℕ) (B P : Matrix (Fin q) (Fin q) Ω), IsUnit P.det → EntriesValueGt (Statement.gaugeTransform D B P) ((s' : ℝ) : EReal) →
      (∀ Q : Matrix (Fin q) (Fin q) Ω, IsUnit Q.det → IsIntegralMatrix (Q * P⁻¹) → IsIntegralMatrix (P * Q⁻¹) →
        EntriesValueGt (Statement.gaugeTransform D B Q) ((s' : ℝ) : EReal)) ∧
      ∀ (M' : Submodule Ω (Fin q → Ω)) (d : ℕ) (E : Matrix (Fin d) (Fin q) Ω) (A : Matrix (Fin d) (Fin d) Ω),
        IsLatticeInterBasis P M' E → entrywiseDeriv D E + E * B = A * E → EntriesValueGt A ((s' : ℝ) : EReal)

variable (k Ω) in

def ConnMatrixValueGeOfLattice : Prop :=
  IsUltrametricDist Ω → ∀ (D : Derivation k Ω Ω) (s' : ℝ), (∀ h : Ω, h ≠ 0 → addVal h + ((s' : ℝ) : EReal) ≤ addVal (D h)) →
    ∀ (q : ℕ) (B P : Matrix (Fin q) (Fin q) Ω), IsUnit P.det → EntriesValueGe (Statement.gaugeTransform D B P) ((s' : ℝ) : EReal) →
      (∀ Q : Matrix (Fin q) (Fin q) Ω, IsUnit Q.det → IsIntegralMatrix (Q * P⁻¹) → IsIntegralMatrix (P * Q⁻¹) →
        EntriesValueGe (Statement.gaugeTransform D B Q) ((s' : ℝ) : EReal)) ∧
      ∀ (M' : Submodule Ω (Fin q → Ω)) (d : ℕ) (E : Matrix (Fin d) (Fin q) Ω) (A : Matrix (Fin d) (Fin d) Ω),
        IsLatticeInterBasis P M' E → entrywiseDeriv D E + E * B = A * E → EntriesValueGe A ((s' : ℝ) : EReal)

def ScaledCompanionBasisIsBasis (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (D : Derivation k Ω Ω) (q : ℕ) (B : Matrix (Fin q) (Fin q) Ω) (v α : Fin q → Ω) (s₀ : ℝ),
    IsCyclicVectorData D B v α → s₀ ∈ divisibleValueGroup K →
    IsUnit (scaledCompanionBasis F D B v s₀).det ∧ Statement.gaugeTransform D B (scaledCompanionBasis F D B v s₀) = scaledCompanionMatrix F D α s₀ ∧
      (∀ i : ℕ, derivationOrderOn (frameFieldAlgClosure F) (fun a => D a) ≤ addVal (scaledCompanionDiag F D s₀ i)) ∧
      (((s₀ : ℝ) : EReal) ≤ cyclicSlope α →
        ∀ j : Fin q, ((s₀ : ℝ) : EReal) ≤ addVal (α j * F.valuePow (-(((q : ℝ) - 1 - ((j : ℕ) : ℝ)) * s₀)))) ∧
      (((s₀ : ℝ) : EReal) ≤ cyclicSlope α → ((s₀ : ℝ) : EReal) ≤ derivationOrderOn (frameFieldAlgClosure F) (fun a => D a) →
        EntriesValueGe (Statement.gaugeTransform D B (scaledCompanionBasis F D B v s₀)) ((s₀ : ℝ) : EReal))

def LinearConnBasisOfEigenvalueBound (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (q : ℕ) (B : Matrix (Fin q) (Fin q) Ω) (s₀ : ℝ), s₀ ∈ divisibleValueGroup K → ((s₀ : ℝ) : EReal) ≤ minEigenvalueVal B →
    ∃ P : Matrix (Fin q) (Fin q) Ω, IsUnit P.det ∧ EntriesValueGe (Statement.gaugeTransform (0 : Derivation k Ω Ω) B P) ((s₀ : ℝ) : EReal)

def IntegralNonNilpotentAtLevel (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (D : Derivation k Ω Ω) (q : ℕ) (B : Matrix (Fin q) (Fin q) Ω) (s : ℝ), IsAdmissibleLevel F D s →
    ((s : ℝ) : EReal) < derivationOrderOn (frameFieldAlgClosure F) (fun a => D a) ∧
    (∀ h : Ω, h ≠ 0 → addVal h + ((s : ℝ) : EReal) < addVal (D h)) ∧
    (∀ v α : Fin q → Ω, IsCyclicVectorData D B v α → cyclicSlope α = ((s : ℝ) : EReal) →
      IsUnit (scaledCompanionBasis F D B v s).det ∧ IsIntegralMatrix (F.valuePow (-s) • Statement.gaugeTransform D B (scaledCompanionBasis F D B v s)) ∧
      IsSmallMatrix (F.valuePow (-s) • Statement.gaugeTransform D B (scaledCompanionBasis F D B v s) -
        Curves.Local.NormalModule.companion (fun j : Fin q => α j * F.valuePow (-(((q : ℝ) - ((j : ℕ) : ℝ)) * s)))) ∧
      ¬ IsSmallMatrix ((F.valuePow (-s) • Statement.gaugeTransform D B (scaledCompanionBasis F D B v s)) ^ q)) ∧
    (D = 0 → minEigenvalueVal B = ((s : ℝ) : EReal) →
      ∃ P : Matrix (Fin q) (Fin q) Ω, IsUnit P.det ∧ IsIntegralMatrix (F.valuePow (-s) • Statement.gaugeTransform D B P) ∧
        ¬ IsSmallMatrix ((F.valuePow (-s) • Statement.gaugeTransform D B P) ^ q))

def ExistsApproxDerivationOnTopField (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ T : BlockTower Ω, T.IsMaximalThick F → ∀ D ∈ Curves.Local.Derivations.boundedDerivations k Ω, ∀ c : ℝ,
    ∃ Dsh : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks),
      ((c : ℝ) : EReal) ≤ derivationOrderOn (T.stageField F T.numBlocks) (fun h => D h - (Dsh h : Ω))

def AdjointActionSmallBasis (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ A : AlgebroidData k Ω, A.IsLieRinehart → ∀ N₂ : AlgebroidModule A, N₂.IsFlat → IsotropyActsNonNilpotently N₂ →
    ∀ (X : Fin A.ρ → Ω) (s : ℝ), IsAdmissibleLevel F (A.anchor X) s →
    ∃ Y c : Matrix (Fin A.ρ) (Fin A.ρ) Ω, IsUnit Y.det ∧ (∀ j, A.bracket X (Y j) = ∑ l, c j l • Y l) ∧
      EntriesValueGt c ((s : ℝ) : EReal)

def UniqueResidueSplitting (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (D : Derivation k Ω Ω) (s : ℝ), IsAdmissibleLevel F D s →
    ∀ (q : ℕ) (B P : Matrix (Fin q) (Fin q) Ω) (P₁ P₂ : Polynomial Ω), IsUnit P.det →
    IsIntegralMatrix (F.valuePow (-s) • Statement.gaugeTransform D B P) → P₁.Monic → P₂.Monic → IsIntegralPoly P₁ → IsIntegralPoly P₂ →
    1 ≤ P₁.natDegree → 1 ≤ P₂.natDegree → IsCoprimeResidue P₁ P₂ →
    PolyResidueEq (F.valuePow (-s) • Statement.gaugeTransform D B P).charpoly (P₁ * P₂) →
    ∃ M₁ M₂ : Submodule Ω (Fin q → Ω), IsResidueSplitting F D B P s P₁ P₂ M₁ M₂ ∧
      ∀ M₁' M₂' : Submodule Ω (Fin q → Ω), IsResidueSplitting F D B P s P₁ P₂ M₁' M₂' → M₁' = M₁ ∧ M₂' = M₂

def ResidueSplittingSubmodules (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ A : AlgebroidData k Ω, A.IsLieRinehart → ∀ N₂ : AlgebroidModule A, N₂.IsFlat → IsotropyActsNonNilpotently N₂ → ∀ M : AlgebroidModule A, M.IsFlat →
    ∀ (X : Fin A.ρ → Ω) (s : ℝ), IsAdmissibleLevel F (A.anchor X) s →
    ∀ (P : Matrix (Fin M.rank) (Fin M.rank) Ω) (P₁ P₂ : Polynomial Ω), IsUnit P.det →
    IsIntegralMatrix (F.valuePow (-s) • Statement.gaugeTransform (A.anchor X) (M.connMatrixAt X) P) → P₁.Monic → P₂.Monic → IsIntegralPoly P₁ → IsIntegralPoly P₂ →
    1 ≤ P₁.natDegree → 1 ≤ P₂.natDegree → IsCoprimeResidue P₁ P₂ →
    PolyResidueEq (F.valuePow (-s) • Statement.gaugeTransform (A.anchor X) (M.connMatrixAt X) P).charpoly (P₁ * P₂) →
    ∀ M₁ M₂ : Submodule Ω (Fin M.rank → Ω), IsResidueSplitting F (A.anchor X) (M.connMatrixAt X) P s P₁ P₂ M₁ M₂ →
      ∀ Y : Fin A.ρ → Ω, IsNablaStable (A.anchor Y) (M.connMatrixAt Y) M₁ ∧ IsNablaStable (A.anchor Y) (M.connMatrixAt Y) M₂

def FlatModuleDecomposes (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ A : AlgebroidData k Ω, A.IsLieRinehart → ∀ N₂ : AlgebroidModule A, N₂.IsFlat → IsotropyActsNonNilpotently N₂ → ∀ M : AlgebroidModule A, M.IsFlat →
    ∃ T : TurrittinDecomp M, T.IsTurrittin F

def TauUltrametricSeminorm (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (A : AlgebroidData k Ω) (N₁ N₂ : AlgebroidModule A) (T₁ : TurrittinDecomp N₁) (T₂ : TurrittinDecomp N₂), A.IsLieRinehart →
    (∀ X Y : Fin A.ρ → Ω, min (tauSeminorm F T₁ T₂ X) (tauSeminorm F T₁ T₂ Y) ≤ tauSeminorm F T₁ T₂ (X + Y)) ∧
    (∀ (c : Ω) (X : Fin A.ρ → Ω), tauSeminorm F T₁ T₂ (c • X) = addVal c + tauSeminorm F T₁ T₂ X) ∧
    (∀ X : Fin A.ρ → Ω, tauSeminorm F T₁ T₂ X = ⊤ ∨ ∃ g ∈ divisibleValueGroup K, tauSeminorm F T₁ T₂ X = ((g : ℝ) : EReal))

def StarConditionIffPhiLtTau (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (A : AlgebroidData k Ω) (N₁ N₂ : AlgebroidModule A) (T₁ : TurrittinDecomp N₁) (T₂ : TurrittinDecomp N₂), A.IsLieRinehart →
    N₁.IsFlat → N₂.IsFlat → T₁.IsTurrittin F → T₂.IsTurrittin F →
    ∀ X : Fin A.ρ → Ω, BothConnMatricesAboveAnchorOrder F N₁ N₂ X ↔ A.anchorOrder X < tauSeminorm F T₁ T₂ X

def CyclicLevelGtPhi (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ A : AlgebroidData k Ω, A.IsLieRinehart → ∀ (N : AlgebroidModule A) (X : Fin A.ρ → Ω), A.anchorOrder X < A.horizontalOrder F X → HasConnMatrixAboveAnchorOrder N X →
    ∀ (d : ℕ) (E : Matrix (Fin d) (Fin N.rank) Ω) (Bs : Matrix (Fin d) (Fin d) Ω), 0 < d →
      LinearIndependent Ω E → entrywiseDeriv (A.anchor X) E + E * N.connMatrixAt X = Bs * E →
      ∀ v α : Fin d → Ω, IsCyclicVectorData (A.anchor X) Bs v α → A.anchorOrder X < cyclicSlope α

def StarConditionSymmetric (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (A : AlgebroidData k Ω) (N₁ N₂ : AlgebroidModule A) (S : AlgebroidSymmetry N₁ N₂), A.IsLieRinehart → S.IsSymmetry F →
    ∀ X : Fin A.ρ → Ω, BothConnMatricesAboveAnchorOrder F N₁ N₂ X ↔ BothConnMatricesAboveAnchorOrder F N₁ N₂ (S.actAlgebroid X)

def AnchorNeZeroOfTauInfinite (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (A : AlgebroidData k Ω) (N₁ N₂ : AlgebroidModule A) (T₁ : TurrittinDecomp N₁) (T₂ : TurrittinDecomp N₂), A.IsLieRinehart →
    N₁.IsFlat → N₂.IsFlat → IsotropyActsNonNilpotently N₂ → T₁.IsTurrittin F → T₂.IsTurrittin F →
    ∀ X : Fin A.ρ → Ω, X ≠ 0 → tauSeminorm F T₁ T₂ X = ⊤ → A.anchor X ≠ 0 ∧ A.anchorOrder X < tauSeminorm F T₁ T₂ X

def TauFiniteInTerminalCase (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (A : AlgebroidData k Ω) (N₁ N₂ : AlgebroidModule A) (T₁ : TurrittinDecomp N₁) (T₂ : TurrittinDecomp N₂), A.IsLieRinehart →
    N₁.IsFlat → N₂.IsFlat → IsotropyActsNonNilpotently N₂ → T₁.IsTurrittin F → T₂.IsTurrittin F →
    (∀ X : Fin A.ρ → Ω, X ≠ 0 → tauSeminorm F T₁ T₂ X ≤ A.anchorOrder X) →
    ∀ X : Fin A.ρ → Ω, X ≠ 0 → tauSeminorm F T₁ T₂ X < ⊤

def ExistsDegreeZeroPhiLtTau (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (A : AlgebroidData k Ω) (N₁ N₂ : AlgebroidModule A) (T₁ : TurrittinDecomp N₁) (T₂ : TurrittinDecomp N₂) (Ξ : Type) [AddCommGroup Ξ]
    [Finite Ξ] (deg : Fin A.ρ → Ξ),
    A.IsLieRinehart → N₁.IsFlat → N₂.IsFlat → T₁.IsTurrittin F → T₂.IsTurrittin F →
    (∀ j, deg j ≠ 0 → A.basisAnchor j = 0 ∧ ∀ i, A.boundaryCoeff j i = 0) →
    (∀ σ ∈ decompositionGroup K, ∃ S : AlgebroidSymmetry N₁ N₂, S.IsSymmetry F ∧ S.algebroidMatrix = 1 ∧ ∀ h : Ω, ContinuousExtensionMapsTo K σ h (S.fieldAut h)) →
    (∀ ch : Multiplicative Ξ →* Ωˣ, ∃ S : AlgebroidSymmetry N₁ N₂, S.IsSymmetry F ∧ S.fieldAut = AlgEquiv.refl ∧
      S.algebroidMatrix = Matrix.diagonal (fun j => ((ch (Multiplicative.ofAdd (deg j)) : Ωˣ) : Ω))) →
    (∃ X : Fin A.ρ → Ω, X ≠ 0 ∧ A.anchorOrder X < tauSeminorm F T₁ T₂ X) →
    ∃ X : Fin A.ρ → Ω, (∀ j, X j ∈ K) ∧ (∀ j, deg j ≠ 0 → X j = 0) ∧ A.anchorOrder X < tauSeminorm F T₁ T₂ X

end Foliation.AllRanks.Local.Splitting
