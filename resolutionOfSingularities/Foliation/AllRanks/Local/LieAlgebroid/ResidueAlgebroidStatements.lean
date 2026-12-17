import Foliation.AllRanks.Local.LieAlgebroid.GeometricObjects

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Curves.Local.Derivations Curves.Local.ThickTowers Statement.RationalCharts Slicing Splitting

open Classical in

def TangentModuleGradedFree : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E), D.IsValidWithoutDensity n ρ →

    (∀ X Y : Derivation k E E, IsFoliationLogDerivation D X → IsFoliationLogDerivation D Y → IsFoliationLogDerivation D ⁅X, Y⁆) ∧
    (∃ (X : Fin ρ → Derivation k E E) (al : Fin ρ → Fin D.numBoundary → ℤ), IsHomogeneousBasis D X al) ∧
    (∃ nb : Fin D.numBoundary → D.boundaryNormalization, (∀ i, (nb i : E) = D.n i) ∧ IsFreeStronglyGoodAt D.K D.F D.boundaryNormalization nb) ∧

    (∀ (X : Fin ρ → Derivation k E E) (al : Fin ρ → Fin D.numBoundary → ℤ), IsHomogeneousBasis D X al →
      ∀ (Y : Derivation k E E) (g : Fin ρ → Ω), HasResidueCoordinates D X Y g → IsInIsotropyIdeal D Y → ∀ χ : KummerGradingGroup D,
        ∃ Y' : Derivation k E E, HasResidueCoordinates D X Y' (fun j => if gradingDegree D (al j) = χ then g j else 0) ∧ IsInIsotropyIdeal D Y') ∧

    ∃ (np : ℕ) (cp : Fin np → E) (τ : Fin np → Derivation k E E) (e' : ℕ) (nl : Fin e' → E)
      (bl : Fin e' → Fin D.numBoundary → ℤ) (dn : Fin D.numBoundary → Derivation k E E) (dl : Fin e' → Derivation k E E),
      np + D.numBoundary + e' = n ∧ IsHomogeneousParameterCompletion D nl bl ∧ (∀ p, cp p ∈ D.localRing) ∧
      (∀ p, (∀ z ∈ D.boundaryNormalization, τ p z ∈ D.boundaryNormalization) ∧ IsHomogeneousDerivation D 0 (τ p) ∧
        (∀ p', τ p (cp p') = if p = p' then 1 else 0) ∧ (∀ i, τ p (D.n i) = 0) ∧ ∀ l, τ p (nl l) = 0) ∧
      (∀ i, (∀ z ∈ D.boundaryNormalization, dn i z ∈ D.boundaryNormalization) ∧ IsHomogeneousDerivation D 0 (dn i) ∧ (∀ p, dn i (cp p) = 0) ∧
        (∀ i', dn i (D.n i') = if i = i' then D.n i else 0) ∧ ∀ l, dn i (nl l) = 0) ∧
      (∀ l, (∀ z ∈ D.boundaryNormalization, dl l z ∈ D.boundaryNormalization) ∧ IsHomogeneousDerivation D (-bl l) (dl l) ∧ (∀ p, dl l (cp p) = 0) ∧
        (∀ i, dl l (D.n i) = 0) ∧ ∀ l', dl l (nl l') = if l = l' then 1 else 0) ∧
      (∀ X : Derivation k E E,
        X = ∑ p, X (cp p) • τ p + ∑ i, (X (D.n i) / D.n i) • dn i + ∑ l, X (nl l) • dl l) ∧
      ∀ X : Derivation k E E, IsLogDerivation D.boundaryNormalization D.n X ↔
        (∀ p, X (cp p) ∈ D.boundaryNormalization) ∧ (∀ i, X (D.n i) / D.n i ∈ D.boundaryNormalization) ∧ ∀ l, X (nl l) ∈ D.boundaryNormalization

def ResidueLieAlgebroidStructure : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →

    (∀ X : Derivation k E E, IsFoliationLogDerivation D X → PreservesMaxIdeal D X ∧ ∃! δ : Derivation k Ω Ω, IsResidueDerivation D X δ) ∧

    (∃ cst : Fin ρ → Fin ρ → Fin ρ → Ω, IsResidueStructureConstants D ch.basis cst) ∧ (∃ ab : Fin ρ → Fin D.numBoundary → Ω, IsResidueBoundaryCoefficients D ch.basis ab) ∧
    (∀ (anc : Fin ρ → Derivation k Ω Ω) (cst : Fin ρ → Fin ρ → Fin ρ → Ω) (ab : Fin ρ → Fin D.numBoundary → Ω),
      (∀ j, IsResidueDerivation D (ch.basis j) (anc j)) → IsResidueStructureConstants D ch.basis cst → IsResidueBoundaryCoefficients D ch.basis ab →
      let A : AlgebroidData k Ω := ⟨ρ, D.numBoundary, anc, cst, ab⟩
      (∀ a b m, cst a b m ∈ D.residueField) ∧ (∀ a i, ab a i ∈ D.residueField) ∧
      (∀ a, A.basisAnchor a ∈ Curves.Local.Derivations.boundedDerivations k Ω) ∧ (∀ a m, A.structConst a a m = 0) ∧ (∀ a b m, A.structConst b a m = -A.structConst a b m) ∧
      (∀ a b, ⁅A.basisAnchor a, A.basisAnchor b⁆ = ∑ m, A.structConst a b m • A.basisAnchor m) ∧
      (∀ a b c m,
        ((∑ e, A.structConst a b e * A.structConst e c m) - A.basisAnchor c (A.structConst a b m)) +
        ((∑ e, A.structConst b c e * A.structConst e a m) - A.basisAnchor a (A.structConst b c m)) +
        ((∑ e, A.structConst c a e * A.structConst e b m) - A.basisAnchor b (A.structConst c a m)) = 0) ∧
      (∀ (Y : Derivation k E E) (g : Fin A.ρ → Ω), HasResidueCoordinates D ch.basis Y g → (IsInIsotropyIdeal D Y ↔ A.MemIsotropy g)) ∧

      ∀ j, gradingDegree D (ch.basisDegree j) ≠ 0 → anc j = 0 ∧ ∀ i, ab j i = 0) ∧

    ∀ (β : Fin D.numBoundary → ℤ) (Y : Derivation k E E), IsFoliationLogDerivation D Y → IsHomogeneousDerivation D β Y → gradingDegree D β ≠ 0 → IsInIsotropyIdeal D Y

def PhiUltrametricAndBracketCompatible : Prop :=

  (∀ (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (K : IntermediateField k Ω) (F : MonomialFrame K) (A : AlgebroidData k Ω), IsStandardFramedSetup K F → (∀ a, A.basisAnchor a ∈ Curves.Local.Derivations.boundedDerivations k Ω) →
    (∀ X Y : Fin A.ρ → Ω, min (A.anchorOrder X) (A.anchorOrder Y) ≤ A.anchorOrder (X + Y) ∧
      (A.anchorOrder X ≠ A.anchorOrder Y → A.anchorOrder (X + Y) = min (A.anchorOrder X) (A.anchorOrder Y))) ∧
    (∀ (c : Ω) (X : Fin A.ρ → Ω), c ≠ 0 → A.anchorOrder (c • X) = addVal c + A.anchorOrder X) ∧
    ∀ X : Fin A.ρ → Ω, A.anchorOrder X ≤ A.anchorOrderOnBase F X) ∧

  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →
    ∀ (anc : Fin ρ → Derivation k Ω Ω) (cst : Fin ρ → Fin ρ → Fin ρ → Ω) (ab : Fin ρ → Fin D.numBoundary → Ω),
      (∀ j, IsResidueDerivation D (ch.basis j) (anc j)) → IsResidueStructureConstants D ch.basis cst → IsResidueBoundaryCoefficients D ch.basis ab →
      ∀ a b i, ∑ m, cst a b m * ab m i = anc a (ab b i) - anc b (ab a i)

def ResidueConnectionsFlat : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →
    ∀ anc : Fin ρ → Derivation k Ω Ω, (∀ j, IsResidueDerivation D (ch.basis j) (anc j)) →

      (∃ B1 : Fin ρ → Matrix (Fin ch.firstNormalRank) (Fin ch.firstNormalRank) Ω, IsConnectionMatrixFirstNormal D anc ch.firstNormalBasis B1) ∧
      (∃ B2 : Fin ρ → Matrix (Fin ch.complementLength) (Fin ch.complementLength) Ω, IsConnectionMatrixSecondNormal D ch.basis ch.complement B2) ∧
      ∀ bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch →
        (∀ j l l', bd.secondConnectionMatrix j l l' ∈ D.residueField) ∧ (∀ j l l', ch.complementDegreeClass l' ≠ ch.complementDegreeClass l + ch.basisDegreeClass j → bd.secondConnectionMatrix j l l' = 0) ∧

        bd.firstNormalModule.IsFlat ∧ bd.secondNormalModule.IsFlat ∧

        ∀ g : Fin ρ → Ω, bd.toAlgebroid.anchor g = 0 → bd.firstNormalModule.connMatrixAt g = 0

def IsotropyActsWithoutNilpotents : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →
    ∀ bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch → IsotropyActsNonNilpotently bd.secondNormalModule

def ResidueDataSymmetries : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →
    Finite (KummerGradingGroup D) ∧
    ∀ bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch →
      (∀ σ ∈ decompositionGroup D.residueField, ∃ S : AlgebroidSymmetry bd.firstNormalModule bd.secondNormalModule, S.IsSymmetry ch.frameOfResidueField ∧ S.algebroidMatrix = 1 ∧ S.moduleMatrix₂ = 1 ∧
        ∀ h : Ω, ContinuousExtensionMapsTo D.residueField σ h (S.fieldAut h)) ∧
      ∀ chr : Multiplicative (KummerGradingGroup D) →* Ωˣ, ∃ S : AlgebroidSymmetry bd.firstNormalModule bd.secondNormalModule, S.IsSymmetry ch.frameOfResidueField ∧ S.fieldAut = AlgEquiv.refl ∧
        S.algebroidMatrix = Matrix.diagonal (fun j => ((chr (Multiplicative.ofAdd (ch.basisDegreeClass j)) : Ωˣ) : Ω)) ∧ S.moduleMatrix₁ = 1 ∧
        S.moduleMatrix₂ = Matrix.diagonal (fun l => ((chr (Multiplicative.ofAdd (ch.complementDegreeClass l)) : Ωˣ) : Ω))

def ExistsMatrixModelOfResidueAlgebroid : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →
    Finite (KummerGradingGroup D) ∧
    ∃ bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch ∧ bd.toAlgebroid.IsLieRinehart ∧ bd.firstNormalModule.IsFlat ∧ bd.secondNormalModule.IsFlat ∧ IsotropyActsNonNilpotently bd.secondNormalModule ∧
      (∀ g : Fin ρ → Ω, bd.toAlgebroid.anchor g = 0 → bd.firstNormalModule.connMatrixAt g = 0) ∧
      (∀ a b m, bd.structureConstants a b m ∈ D.residueField) ∧ (∀ a i, bd.boundaryCoefficients a i ∈ D.residueField) ∧ (∀ j l l', bd.secondConnectionMatrix j l l' ∈ D.residueField) ∧
      (∀ j, ch.basisDegreeClass j ≠ 0 → bd.anchor j = 0 ∧ ∀ i, bd.boundaryCoefficients j i = 0) ∧
      (∀ j l l', ch.complementDegreeClass l' ≠ ch.complementDegreeClass l + ch.basisDegreeClass j → bd.secondConnectionMatrix j l l' = 0) ∧
      (∀ (Y : Derivation k E E) (g : Fin ρ → Ω), HasResidueCoordinates D ch.basis Y g → (IsInIsotropyIdeal D Y ↔ bd.toAlgebroid.MemIsotropy g)) ∧
      (∀ σ ∈ decompositionGroup D.residueField, ∃ S : AlgebroidSymmetry bd.firstNormalModule bd.secondNormalModule, S.IsSymmetry ch.frameOfResidueField ∧ S.algebroidMatrix = 1 ∧ S.moduleMatrix₂ = 1 ∧
        ∀ h : Ω, ContinuousExtensionMapsTo D.residueField σ h (S.fieldAut h)) ∧
      ∀ chr : Multiplicative (KummerGradingGroup D) →* Ωˣ, ∃ S : AlgebroidSymmetry bd.firstNormalModule bd.secondNormalModule, S.IsSymmetry ch.frameOfResidueField ∧ S.fieldAut = AlgEquiv.refl ∧
        S.algebroidMatrix = Matrix.diagonal (fun j => ((chr (Multiplicative.ofAdd (ch.basisDegreeClass j)) : Ωˣ) : Ω)) ∧ S.moduleMatrix₁ = 1 ∧
        S.moduleMatrix₂ = Matrix.diagonal (fun l => ((chr (Multiplicative.ofAdd (ch.complementDegreeClass l)) : Ωˣ) : Ω))

def ExistsUnitChartOfImageNotContinuous : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E), D.IsValid n ρ → D.StandingConventions → ¬ ImageLiesInContinuous D →
    ∃ (C : RationalChart D) (X : Derivation k E E) (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c),
      IsSlicingWitness D C X al cg p0

def ExistsUnitChartOfPhiLtTau : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →
    ∀ bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch →
    ∀ (T₁ : TurrittinDecomp bd.firstNormalModule) (T₂ : TurrittinDecomp bd.secondNormalModule), T₁.IsTurrittin ch.frameOfResidueField → T₂.IsTurrittin ch.frameOfResidueField →
    ∀ g : Fin ρ → Ω, (∀ j, g j ∈ D.residueField) → (∀ j, ch.basisDegreeClass j ≠ 0 → g j = 0) →
      bd.toAlgebroid.anchorOrder g < tauSeminorm ch.frameOfResidueField T₁ T₂ g →
      ∃ (C : RationalChart D) (X : Derivation k E E) (cg : Fin C.r → ℤ) (p0 : Fin C.c), IsSlicingWitness D C X 0 cg p0

def ResolvedUnlessTerminal : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → SlicingLemmaAt D n ρ →

    (¬ ImageLiesInContinuous D → HasRationalGoodChart D) ∧

    (ImageLiesInContinuous D → ∀ bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch →
      ∀ (T₁ : TurrittinDecomp bd.firstNormalModule) (T₂ : TurrittinDecomp bd.secondNormalModule), T₁.IsTurrittin ch.frameOfResidueField → T₂.IsTurrittin ch.frameOfResidueField →
      (∃ g : Fin ρ → Ω, g ≠ 0 ∧ bd.toAlgebroid.anchorOrder g < tauSeminorm ch.frameOfResidueField T₁ T₂ g) → HasRationalGoodChart D)

end Foliation.AllRanks.Local.LieAlgebroid
